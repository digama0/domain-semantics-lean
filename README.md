# DomainSemantics

A Lean 4 formalisation of a denotational semantics for a dependently
typed λ-calculus with Π, Σ, `Nat`, `Unit`, a proof-relevant identity
type, a fixpoint `Y`, and `Type : Type`. From it come Π-, Σ- and
Id-injectivity, fifteen no-confusion principles, type uniqueness, subject
reduction and progress.

The semantics interprets a term by its **observations**: finite tokens
(heads, acceptances, rows of a function, components of a pair) that it
can be seen to produce at a stage, under a substitution and a valuation
of its variables by tokens. A type is interpreted by the tokens it
accepts, keyed by a term of the type up to definitional equality, so
typing is realizability: every observation of a well-typed term is below
one that realizes the term at an observation of its type. The model
follows `observations.tex`; the module docstrings point to its
definitions. There is no logical relation and no adequacy theorem: every
syntactic consequence is read off soundness directly, by moving a probe
observation across a definitional equality (`Inversion.lean`).

## Compilation

```sh
lake build
```

Build dependencies — [Lean 4](https://lean-lang.org/) (toolchain pinned
via `lean-toolchain`) and [batteries](https://github.com/leanprover-community/batteries).

To rebuild a single file:

```sh
lake build DomainSemantics.Consequences
```

## Validation

Axiom checks for the eleven headline theorems are baked into
`DomainSemantics.lean` using `#guard_msgs`. They are stated for
`IsDefEq₀` (notation `⊢₀`), the judgment of `DefEq.lean`'s rule list:

* `IsDefEq.sound`: soundness of the interpretation
* `IsDefEq.iff`: the instrumented `IsDefEq` and the standard `IsDefEq₀` agree
* `forallE_inv'`: Π-injectivity
* `sort_inv'`: sort injectivity
* `sort_forallE_inv'`: no confusion (one of fifteen)
* `IsDefEq.uniq'`: type uniqueness
* `IsDefEq.uniq_sort`: sort uniqueness
* `WHRed.subject_red'`: subject reduction for weak-head reduction
* `progress'`: closed well-typed terms are values or step
* `zero_ne_succ_zero`: the equational theory is not the total relation
* `not_UIP`: definitional UIP fails (the identity type is proof-relevant)

Each line pins the expected axiom list to exactly `[propext, Quot.sound]`,
so **the development is choice-free**: nothing in it uses
`Classical.choice`.

Any `sorryAx` or project-specific axiom that leaks into a dependency
changes the printed output and fails the build, so a successful
`lake build` is the validation step. There are no `sorry`s and no project
axioms.

What is **not** claimed: consistency. `Y` inhabits every type at every
sort, which with `Type : Type` is deliberate. The non-triviality claim is
about the *equational* theory, and `zero_ne_succ_zero` and `not_UIP` are
its witnesses.

## File map

Files in dependency order. `Regular.lean` branches off `DefEq.lean` and
rejoins at the soundness of `nat` and at `Inversion.lean`; otherwise the
chain is linear. Lines are of Lean source.

| File | Lines | Role |
|---|---:|---|
| [`Basic.lean`](DomainSemantics/Basic.lean) | 13 | The batteries `simp` attributes the project wants on by default. |
| [`Lift.lean`](DomainSemantics/Lift.lean) | 67 | `Lift`: a term-level representation of de Bruijn weakening, used by every later weakening lemma. |
| [`Term.lean`](DomainSemantics/Term.lean) | 331 | Syntax (`Term`), the substitution monoid (`Subst`) and its laws, and contexts (`Lookup`, `Ctx.Lift'`). |
| [`DefEq.lean`](DomainSemantics/DefEq.lean) | 1478 | The standard judgment `IsDefEq₀` (`⊢₀`), the instrumented `IsDefEq` (`⊢`), context well-formedness `Ctx.WF`, the two-sided `Ctx.SubstEq`, and the substitution theorem `IsDefEq.subst'` every later file runs on. |
| [`Regular.lean`](DomainSemantics/Regular.lean) | 229 | Regularity: the subterms of a well-typed term are well typed, read off the judgment's own premises, one shallow inversion per former. |
| [`Token.lean`](DomainSemantics/Token.lean) | 563 | Tokens: labels, `Same` keys, `Token`, well-formedness, the order `Token.LE` (relating well-formed tokens only), and realizers `Token.HasType`. |
| [`Interp.lean`](DomainSemantics/Interp.lean) | 580 | `Interp`, the interpretation as an inductive relation: `bot` and `join` plus one generator per clause, with the order below it inlined; downward closure, monotonicity in the valuation, weakening and substitution (`Interp.subst_iff`, finite support). |
| [`Judgement.lean`](DomainSemantics/Judgement.lean) | 88 | Admissible valuations `Adm` (binary, along two definitionally equal substitutions) and the semantic judgements `SoundEq`, `SoundTy`, `Sound`. |
| [`Sound/Basic.lean`](DomainSemantics/Sound/Basic.lean) | 184 | The structural rules, variables, the constants, and the semantic propositions (`SoundTy.prop`, `SoundTy.noAccept`). |
| [`Sound/Pi.lean`](DomainSemantics/Sound/Pi.lean) | 251 | Π: formation, λ, application, β and η. |
| [`Sound/Sigma.lean`](DomainSemantics/Sound/Sigma.lean) | 258 | Σ: formation, pairs, projections, their β-rules and η. |
| [`Sound/Prop.lean`](DomainSemantics/Sound/Prop.lean) | 16 | Proof irrelevance. |
| [`Sound/Nat.lean`](DomainSemantics/Sound/Nat.lean) | 212 | `succ`, case analysis and its ι-rules. |
| [`Sound/Y.lean`](DomainSemantics/Sound/Y.lean) | 50 | The fixed point and its unfolding. |
| [`Sound/Id.lean`](DomainSemantics/Sound/Id.lean) | 117 | Identity types, `refl`, transport and its computation rule. |
| [`Sound.lean`](DomainSemantics/Sound.lean) | 67 | `IsDefEq.sound`, by induction on the derivation, one lemma per rule. |
| [`Inversion.lean`](DomainSemantics/Inversion.lean) | 169 | Π-, Σ- and Id-injectivity, fifteen no-confusion principles, and `zero_ne_succ_zero`, each by a probe that soundness moves across the equation. |
| [`Consequences.lean`](DomainSemantics/Consequences.lean) | 987 | Type uniqueness, sort uniqueness, `IsDefEq.iff`, canonical forms, weak-head reduction `WHRed` with subject reduction, progress, `not_UIP`. |
| [`DomainSemantics.lean`](DomainSemantics.lean) | 70 | Umbrella and axiom board. |
