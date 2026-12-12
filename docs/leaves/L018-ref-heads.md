# L018 General ref heads

The rule tree stores `p.q[k].r := v` at `p.q`. For each answer of the body, the
remaining head terms give a path and a leaf. An absent value means `true`.
`contains` contributes one set member. Undefined terms contribute nothing, and
a partial document with no contributions is `{}`.

Before module checks, an object rule sharing its prefix with only ref rules
becomes a one-segment ref rule. This keeps all compiler checks in place.
Iterating head refs also run at the end of the body so their bindings are
available to other head terms, including a `contains` element.

## Merging and lookup

The evaluator collects contributions from the prefix and its descendants.
Branches merge by Rego key equality, keeping the first key spelling. Sets union
and complete leaves must agree. Different kinds at one path conflict, including
adding a field inside a complete object. The error is `object keys must be unique`.
Complete and set children use their own evaluators. Functions add no document.

A lookup evaluates the requested keys up to the first unbound variable and
filters contributions as their keys become known. This skips conflicts under
other keys. Iteration reads the selected document in full. Only whole values
enter the context cache. Outside these subtrees the existing data walker handles
base and virtual documents. L019 and L020 own general extent and merge behavior.

## Parsing and limits

At the first registered literal or collection parser, adjacent `keyword.`
tokens in the remaining input become names. A dot after a boolean or null in an
earlier term can also start a ref. Ordinary keyword constructs keep their syntax.
Before any such hook runs, module parsing can still consume `default.` or
`import.` as declarations, or `else.`, `if.` and `in.` as continuations.

The modules stage checks recursion by ground prefix. It can reject a rule
reading a descendant of its own prefix even when later segments look disjoint.
