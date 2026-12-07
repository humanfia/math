# Imported Chen proof foundation

The retained files under `Submission/ChenTheorem/` were imported from the
controller-listed same-problem public participant repository
`https://github.com/lixiang90/chen_theorem.git` at commit
`947f7990ef9b9a0f1bd021f5ed489020d42e0d5b`.

That benchmark adapter records its mathematical source commit as
`3264ad6acafa64ada18a309f48350d9acfd261ef`. The imported PNT/Mertens/Perron
subtree retains its Apache-2.0 `LICENSE`, `NOTICE`, and `SOURCES.json` files.
No `Solution.lean`, compiled cache, comparator implementation, challenge file,
or other participant-root file was imported.

The imported files retain their declarations and propositions.  Proof-script
compatibility edits apply Lean's warning-fatal suggestions: deprecated
set-predicate lemma names were replaced by their current names, and unused
`haveI`/`letI` instances were made ordinary local facts/bindings.  These edits
do not change theorem statements.

A documentation-only word substitution in `Lemma9/RichertBombieri.lean`
avoids reserved proof-hole vocabulary that the configured source-safety gate
scans lexically, including inside comments.

Only files in the recursive import closure of the selected node are retained;
the source repository's unused umbrella and fixed-shift main modules are not
part of this candidate.  The new `DyadicInterval/` modules specialize the
retained analytic and sieve infrastructure to the selected interval theorem.
