// A partial document is a branch, a collection of "contains" elements, or a single
// complete value. Keep that distinction until all contributions have been seen, even
// when the complete value happens to be an object or a set.
import { CODES, regoError } from '../../core/errors.js';
import { equal, keyOf, objectOf, setOf } from '../../core/value.js';

function conflict() {
  throw regoError(CODES.evalConflict, 'object keys must be unique');
}

function slot(parent, key, kind) {
  const id = keyOf(key);
  let child = parent.children.get(id);
  if (!child) {
    child = { key, kind };
    if (kind === 'branch') child.children = new Map();
    if (kind === 'set') child.members = [];
    parent.children.set(id, child);
  }
  if (child.kind !== kind) conflict();
  return child;
}

export function insert(root, path, kind, value) {
  let parent = root;
  for (let i = 0; i < path.length - 1; i++) parent = slot(parent, path[i], 'branch');
  const leaf = slot(parent, path.at(-1), kind);
  if (kind === 'set') {
    for (const member of value) leaf.members.push(member);
  } else if (kind === 'complete') {
    if (leaf.value === undefined) leaf.value = value;
    else if (!equal(value, leaf.value)) conflict();
  }
}

export function document(node) {
  if (node.kind === 'complete') return node.value;
  if (node.kind === 'set') return setOf(node.members);
  const entries = [];
  for (const child of node.children.values()) entries.push([child.key, document(child)]);
  return objectOf(entries);
}
