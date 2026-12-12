# L032-declarations

The `declarations` stage checks local names in body order. It reports `rego_compile_error` at the declaration
that conflicts with an earlier use of the name.

| Message | Earlier use in this scope |
| --- | --- |
| `var x assigned above` | An assignment by `:=` |
| `var x declared above` | A declaration by `some`, `some … in` or `every` |
| `var x referenced above` | A direct read with no enclosing declaration to bind it |

A rule's arguments and body share a scope. Each alternative, comprehension, `every` body, explicit logical
operand and other nested body gets its own scope. Implicit operands share their enclosing scope. Rule and
comprehension heads see the body's declarations. A child may read an outer name and then shadow it. Reads
inside a child or a negation do not count in the parent.

An assignment reads its right side, `with` values and object pattern keys before binding variables. Object
values follow scalar key order when all keys are scalar. Iteration reads the domain first. Repeated names
within one iteration pattern unify. Wildcards, function names and `with` targets do not count as reads.

In a query, reading bare `input` or `data` counts against a later declaration of that name. Reading a path
such as `input.s` leaves the root available, consistent with L012. An ordinary ref such as `a.b` reads `a`,
and a variable path segment such as `i` in `input[i]` still counts.

The stage collects one error per name per scope, in program order with the query last. It sees only programs
that passed `modules` and `locals`. Their checks can report flat duplicates, self-references, unsafe names,
invalid targets, unused declarations or a self-naming iteration domain first. This stage leaves those errors
in place. Tests exercise syntax still missing from the parser directly on the AST.
