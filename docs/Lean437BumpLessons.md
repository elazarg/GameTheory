# Lean 4.37 / Mathlib v4.37.0: bump lessons for clients

GameTheory uses released Lean and Mathlib 4.37.0. The base package version is
4.37.0.

## Dependency pins

| Component | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0` |
| Mathlib requirement | `v4.37.0` |
| Resolved Mathlib commit | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` |
| fixed-point-theorems | `94866af245a7ed7a11d04ffdc11dda993e653755` |

The [fixed-point update](https://github.com/elazarg/fixed-point-theorems-lean4/commit/94866af245a7ed7a11d04ffdc11dda993e653755)
replaces `continuous_subtype_val` and `Finset.nonempty_iff_ne_empty`. Its strict
standalone build (`lake build --wfail`) passed 6,773 jobs, and all six theorem
endpoints use only the standard axioms.

The optional complexity package now uses the same toolchain and Mathlib
requirement. CSLib had no `v4.37.0` release when the base package was
bumped, so its CSLib pin and `cslib-frontier` subset remain at 4.36.0. Move them
when CSLib releases `v4.37.0`, then run `python scripts/audit.py --complexity`.

## Renamed and restated Mathlib declarations

Deprecated names fail under `warningAsError`. Most of them have a direct
replacement:

| Old | New |
|---|---|
| `continuous_subtype_val` | `continuous_subtypeVal` |
| `pow_le_pow_right'` | `pow_le_pow_right` |
| `Nonneg.property` | `Nonneg.val_nonneg` (or the subtype projection `.2`) |
| `Finsupp.smul_apply` | root `smul_apply` |
| `Finset.sum_apply'` | root `sum_apply` |
| `lp.coeFn_sub` | `FunLike.coe_sub` |

A few replacements changed their statement:

- `Finset.nonempty_iff_ne_empty` (`s.Nonempty ↔ s ≠ ∅`) becomes
  `Finset.ne_empty_iff_nonempty` (`s ≠ ∅ ↔ s.Nonempty`): swap `mp` and `mpr`, or
  rewrite with `←`.
- `Matrix.rank_eq_finrank_span_row` (`A.rank = finrank …`) becomes
  `Matrix.finrank_span_range_row` (`finrank … = A.rank`): drop the `←` of an
  existing rewrite.
- `Finsupp.single_apply` now states `single a b a' = if a' = a then b else 0`.
  Proofs of the old orientation use
  `Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)`. Case splits on
  `a = b` after rewriting with it need `Ne.symm` in the negative case.
- `lp E p` is now a structure with a `DFunLike` instance, not a subtype: use
  `lp.ext` instead of `Subtype.ext`.
- `Matrix.rank` no longer needs `[Fintype n]` for the column type. The unused
  argument linter then flags that instance on definitions that only take a rank.

## Lean core

- Equation lemmas keep the `have`s of the right-hand side (lean4#16208). After
  `rw [f]` the goal can start with `have h := …; …`, which hides later rewrite
  targets. Add `dsimp only` after the unfolding rewrite.
- `simp [f]` can fail to unfold a function defined by `match` on a dependent
  trace (`subst` fails on a heterogeneous equation while building the match
  equations). When the value is definitional, state it with `rfl` and use it
  directly, as `realActionHistory_injective` does.
- A subset goal over `if relay then {x} else ∅`, proved by
  `cases node <;> simp [...]`, now leaves `relay = false ∨ …`. Split on the
  Boolean parameter as well: `cases node <;> cases relay <;> simp [...]`.

## Validation

```text
python scripts/audit.py
python -B -m unittest discover -s scripts/tests
```

The base audit passed the default build (7,969 jobs), the lint and transitive
axiom-audit build, environment lint, source boundaries, coverage and diagnostic
traces. All 46 tooling regression tests passed.

## Optional complexity package (after CSLib v4.37.0)

CSLib tagged v4.37.0 on 2026-12-16. The cslib-frontier subset
(`complexitylib-community`, branch `gametheory`, now `5c9c9ef`) needed only
imports that Mathlib and CSLib no longer provide transitively, plus removal
of `depthInterpretation`, which CSLib now defines. In the package itself, three
proofs needed `dsimp only` after unfolding a definition whose body starts with
`have`, and `pow_le_pow_right'` became `pow_le_pow_right`. The released-base
pin moved to the v4.37.0 commit. `python scripts/audit.py --complexity` passed
(8,044 and 8,051 jobs), as did the 36 audit regression tests.
