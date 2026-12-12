# L019 virtual documents

Reading a package as a value builds its extent in Rego key order. Empty packages,
partial objects and sets remain visible. Functions and undefined complete rules
drop out. A complete rule can contribute its default.

A data ref follows the rule tree using keys as written. An open variable can
visit one child at a time, so stopping early avoids evaluating later siblings.
When base data contributes keys, iteration uses the merged document. Paths that
continue into base data retain the store's indexing rules.

Ground object lookups request one key. For a dynamic rule head, the evaluator
checks the first dynamic key before evaluating the rest of the head. Whole reads
collect nested objects and union the members of each `contains` leaf. Static
children join through `withDocuments`, which checks for key conflicts. The
context cache stores whole rule values and keeps derived contexts independent.

## Scope

- Base merging follows the evaluation core's shallow behavior until L020.
- L018 owns general ref-head compilation. This leaf handles dispatch on the
  compiled tree. The fallback considers only the first `else` branch until L017.
- The core records the path replaced by a `with data` modifier so iteration
  reads the replacement alone. L029 owns full modifier and merge semantics.
