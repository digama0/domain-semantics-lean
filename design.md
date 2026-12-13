# The observation model: what the definitions are

A map of the proof: what each definition is and why it has the shape it
has. The module docstrings carry the local detail.

Two earlier developments come up for comparison. The **labelled-shape
model** is the one this replaces (`Old/` until its deletion; see the
appendix). **`popl27`** is the Lean development behind *Definitional
Inversion, Without Normalisation*
([arXiv:2607.13662](https://arxiv.org/abs/2607.13662)), kept on the
branch of that name, whose inversion principles come from a logical
relation and an adequacy theorem stacked on soundness. Neither is needed
here: every syntactic consequence is read off soundness directly.

The files, in dependency order: `Term`, `DefEq` and `Regular` are the
syntax and its judgments; `Token` the tokens and their order; `Interp`
the interpretation; `Judgement` the semantic judgements; `Sound` and
`Sound/*` soundness, one lemma per rule; `Inversion` and `Consequences`
what follows from it.

## 0. The syntax and its judgments

**`IsDefEq`** (`DefEq.lean`) exists twice: the raw judgment `Γ ⊢₀ t ≡ t' : A`
and the **instrumented** one `Γ ⊢ t ≡ t' : A`, whose congruence rules carry
their subterms' sort proofs and whose computation rules carry both sides as
typings. `Γ ⊢ t : A` is notation for `Γ ⊢ t ≡ t : A`, so there is no separate
typing judgment. The instrumentation is what makes each shallow inversion
(`Regular.lean`) a single induction, and it is what hands a computation
rule the typing of its left-hand side (§4). `Consequences.lean` proves the
two judgments equivalent after soundness, since the instrumented `trans'`
is what avoids needing sort uniqueness first.

There is one sort of terms: a type is a term of a sort, `sort true` is
`Type` and `sort false` is `Prop`. A type is its own code: there is no
decoding of codes into types, and none is needed (§2).

**`Ctx.WF Γ`** (`⊢ Γ`), by recursion on the context: every entry has a sort
typing in the entries before it. `Ctx.WF' Γ` (`⊢₀ Γ`) is the same against the
raw judgment, and `Ctx.WF.iff` bridges them.

**`Lookup Γ i A`**, de Bruijn lookup: the `i`th entry is `A`, already weakened
over the binders crossed to reach it. Admissibility (§3) asks a realizer of
each variable it can look up.

**`Ctx.Lift' l Γ Γ'`**, context weakening as a relation between a `Lift` and
two contexts. It is the source of truth for `IsDefEq.weak'`, and
`Lookup.weak'` transports a lookup along it.

**`Ctx.SubstEq Γ₀ σ σ' Γ`**: a two-sided typed substitution from `Γ` into
`Γ₀`, each `.cons` carrying the entry's sort proof in the source and its
head's equality in the target. It is the syntactic half of admissibility.

**`WHRed`** (`⤳`), weak-head reduction: β, the two projections, `natCase`,
`Y`, and recursion on the head. It appears only above soundness, in subject
reduction and progress, and is defined there, in `Consequences.lean`.

## 1. Tokens

A token is a finite piece of information about a value: that a type has
a given head, that a type accepts something, what a pair's components or
a function's results are. A value is the ideal of the tokens that hold of
it (§2).

**`Label`**: the syntax a head records: Π, Σ and `Id` with their
components, and `unit r`, `nat`, `zero`, `succ` and `refl` with none.
`Label.WF` asks the components to be well typed, and `Label.Equiv`
compares labels with the same former and judgementally equal components.
Its `refl` constructor is what makes the componentless labels equivalent
to themselves without a case per former.

**`Same Γ A t B u`**: keys `(A, t)` and `(B, u)` with `Γ ⊢ t ≡ u : A` and the
types equal at some sort. It is what an acceptance or a row compares its
key by, so a key depends on its term only up to definitional equality.

**`Token`**: `head l`, `accept A t x`, `left x`, `right x`, `row A t x y`,
`bot` and `join x y`. A token is **atomic** if it is neither `bot` nor a join.
A numeral is a head (`zero` or `succ`) with its predecessor under `left`,
so `nat` needs no token constructor of its own.

**`Token.WF`**: every term is well typed where it is used, the argument of
`left`, `right` and a row's output is atomic, and `bot` is never an argument
of `join`. It is a separate judgement, not part of the type: `Token`
stays a plain inductive and its constructors take no proofs.

**`Token.LE`**, the order, in **cut-free form**: a join is below a token when
both parts are, an atomic token is below a join when it is below one part,
and atomic tokens compare constructor by constructor (heads by
`Label.Equiv`, acceptances by `Same` keys and equivalent contents, rows by
`Same` keys, a larger input and a smaller output). There is no reflexivity
or transitivity rule; both are theorems on well-formed tokens
(`LE.refl`, `LE.trans`), and `LE.wf` says it relates well-formed tokens
only. The cut-free form is what makes inversion of the order a `cases`:
primality (`LE.atomic_join`, an atomic token below a join is below a part)
and `LE.eq_bot` (only `bot` is below `bot`) are each a short induction, and
the second makes `x ≡ ⊥` the decidable `x = .bot`. `Equiv` is `LE` both
ways.

**`sup`, `lefts`, `rights`, `rows`**: the join that drops `bot`, and the
projections and row-batch of a compound token, which are the join over its
components. They are what the clauses use for a pair of compound
components (`lefts w ⊔ rights v`) or a batch of rows with one argument and
one input.

**`Token.HasType Γ t A x T`**, realizing: `x` is,
up to `≡`, a join of tokens `v` with `accept A t v` below `T`. It is an
inductive with `bot`, `accept`, `join` and an `equiv` closure, so
`HasType.sup`, `HasType.mono` (in `T`) and `HasType.move` (along `Same`
keys) are each one induction, and `HasType.atom` reads an atomic token below
a realizer back to an accepted one.

## 2. The interpretation

**`Interp Δ σ ρ e x`** (`Interp.lean`): the token `x` is an observation of the
term `e` at the stage `Δ`, under the substitution `σ` from `e`'s context to
`Δ` and the token valuation `ρ`. The observations of a term form an
ideal: they contain `bot` and are closed under joins and downwards. A type
is interpreted by its heads and the tokens it accepts, so its
interpretation is a typing predicate on tokens, and a type is a value like
any other, which is what `Type : Type` and dependent families need.

**Generators with the order inlined.** Each former has a set of
generators, and its interpretation is the ideal they generate. `bot` and
`join` are constructors, and every other constructor is a generator with
the case of `LE` below it inlined: a head clause takes any `l` with
`Label.Equiv Δ l l₀`, an acceptance any key `Same` as its own and any
contents `Equiv` to the generator's, a λ row any key `Same` as the
argument and any input above the realizer. So `cases` on an `Interp` at
an atomic token leaves only the generators of the term's own former
(`bot` and `join` being refuted by atomicity), and the inversions the
proof needs are a `cases` each. Downward closure (`Interp.le`) is then a
theorem, proved like `LE.trans`: it suffices for atomic tokens
(`Interp.atom_le`), where it is transitivity in the inlined case.
`Interp.wf` says every observation is well formed.

**The clauses**:

- **Universes** have no head. `type` accepts every token, and `prop` every
  token with no acceptance among its join components (`NoAccept`): read as
  a type, such a token accepts nothing. So a proposition's codes already accept nothing, and
  proof irrelevance is a theorem about realizers (§4), not a decoding.
- **Π and Σ** have a head clause (`forallE`, `sigma`) and an acceptance
  clause (`forallE_accept`, `sigma_accept`). A Π-type accepts the rows of `f`
  at an argument `u` whose input realizes `u` at an observation of the domain
  and whose (non-`bot`) outputs realize `app f u` at an observation of the
  codomain read at `u`; a Σ-type accepts `lefts w ⊔ rights v` with `w`
  realizing `fst p` and `v` realizing `snd p` at the codomain read at
  `fst p`. Each clause names the observations `T`, `T'` of the components
  it realizes at, as premises, so nothing is existential in the type.
- **Terms**: a variable observes what is below its token (`bvar`); `lam`
  has the rows at a realized argument, `app` looks the function's rows up
  at the argument; `pair_left`/`pair_right`, `fst`/`snd` project.
- **Unit and identity**: `unit r` and `id r A a b` are heads; `star r` and
  `refl false a` observe only `bot`. `refl true a` observes its head, and
  `id true A a b` accepts `refl` when `a[σ] ≡ b[σ]` (`id_refl`). The head
  on `refl true` is what refutes definitional UIP (§5): a variable of a
  proof-relevant identity type observes only `bot` at the `⊥` valuation,
  and `refl` does not.
- **Natural numbers**: `nat` is a head and accepts the numerals,
  `nat_succ` at a predecessor realized at an observation of `nat`.
  `natCase` has a clause per branch, each with the stage's equation
  `M[σ] ≡ zero` or `M[σ] ≡ succ n`, the successor branch reading the body at
  `n` and a realizer `w` of `n` that is the numeral's predecessor
  (`lefts w`).
- **The fixed point** (`Y`) is observed in steps: a step is a realizer `w`
  of `Y A b` that is itself an observation of `Y A b`, by an earlier step,
  and an observation of the body at `w`. The relation being inductive is
  what makes every observation a finite tree of steps.
- **Transport** (`tr`) observes the tokens below an observation `w` of the
  transported term that realizes the transport at the motive read at the
  target endpoint, at an observation `n` of that endpoint.

**`id_refl`'s endpoint premise.** The clause asks `a[σ] ≡ b[σ]` outright.
Without it the key `(id A a b, refl a)` could not be transported across a
change of substitution, and getting `a ≡ b` from the key's typing would
need inversion of the identity type, which comes after soundness.

## 3. Finite support, and the semantic judgements

**`Valuation = Nat → Token`**, one token per variable, with `push`,
pointwise `WF` and `LE`. A variable could stand for a whole ideal of
tokens, as it does after a substitution, but finite support (below) says
that every observation uses only one token of it, so token valuations
lose nothing.

**Substitution is finite support.** `Interp.subst_iff`: an observation of
`e[τ]` is an observation of `e` at a valuation `ρ'` that gathers one
observation of each `τ i` (`Valuation.Approx`), read at the composite
substitution. From left to right this is **finite support**: an
observation uses only finitely much information about the variables. The
proof collects, by induction on the observation, a finite piece of
information about each variable, joining what two subderivations gather
(`Approx.zip`), and moves the bound variable unchanged under a binder
(`Approx.lift`, `Approx.unlift`). From right to left it is monotonicity
(`Interp.mono`). `Interp.inst_iff` is the instance at `Subst.one a`: an
observation of `b.inst a` is an observation of `b` with the bound variable
read at one observation of `a`. This is what makes β and the unfolding of
`Y` sound. Weakening (`Interp.lift'_iff`) is proved the same way.

**`Adm Δ Γ σ σ' ρ`**, admissibility (`Judgement.lean`): `⊢ Δ`,
`Ctx.SubstEq Δ σ σ' Γ`, a well-formed `ρ`, and for each variable an
observation `T` of its type, at both substitutions, at which `ρ i` realizes
`σ i`. Admissibility is **binary**, like `Ctx.SubstEq`: one token
valuation along two definitionally equal substitutions. Two valuations
with equivalent tokens would be the general form, but by monotonicity a
single valuation loses nothing.
`Adm.symm`, `Adm.left` and `Adm.right` move between the two sides and the
diagonal, and `Adm.push` extends under a binder.

**`SoundEq Γ t t'`**, agreement: at every admissible valuation the two terms
have the same observations, `t` at `σ` and `t'` at `σ'`.

**`SoundTy Γ t A`**, semantic typing: at every admissible diagonal
valuation, each observation of `t` is below an observation of `t` that
realizes `t[σ] : A[σ]` at an observation of `A`: the value of `t` is
generated by realizers.

**`Sound Γ t t' A`** is agreement of `t` and `t'` and semantic typing of `t`.
With one sort of terms, the judgements of types, type equality and term
equality are one. The syntactic judgement is the induction's own
hypothesis, so the record carries only what the model adds. Semantic typing of `t'`
follows (`SoundTy.of_eq`).

## 4. Soundness

`IsDefEq.sound` (`Sound.lean`) takes `⊢ Γ` and a derivation and returns
`Sound`, by induction with one lemma per rule in `Sound/*`. Three patterns
recur.

**Agreement is one direction.** For a congruence rule, `Interp.X_of` proves
that an observation of the left side is one of the right side, by
induction on the observation after `generalize` on the term; the other
direction is the same lemma at the symmetric judgment and `Adm.symm`. The
induction is on `Interp`, not on the token, so the `join` case is free and
the generator cases move their premises across the equation one by one.

**Typing at atomic observations.** `SoundTy.of_atom` reduces semantic typing
to atomic observations, joining the realizers of the components; each
former's typing lemma then inverts one generator. The inversions of the
type side (`Interp.forallE_accept_inv`, `Interp.sigma_accept_inv`) say that
an acceptance in an observation of a Π- or Σ-type is a batch as in its
clause, and are what `SoundTy.row` and `SoundTy.sigma_atom` use to read an
atomic observation of a typed function or pair below an accepted one.

**Computation rules take the left side's soundness.** The instrumented
judgment gives each computation rule the typing of its left-hand side, so
`Sound.beta`, `Sound.Y_unfold`, `Sound.tr_refl`, the pair β-rules and the
ι-rules take that typing's `Sound` as a hypothesis, and prove agreement at
the diagonal (`SoundEq.of_diag`).

Per former:

- **Π** (`Sound/Pi.lean`): an application's observations are the outputs of
  the function's rows at the argument (`Interp.app_rows`); β is
  `inst_iff`; η holds because every atomic observation of a typed function
  is a row (`SoundTy.atom_row`).
- **Σ** (`Sound/Sigma.lean`): an observation of a typed pair is below an
  accepted `lefts w ⊔ rights v` (`SoundTy.sigma_atom`), so `w` observes
  `fst p` and `v` observes `snd p`, and `p` has the observations of
  `pair (fst p) (snd p)`. That is η, at a variable too: the labelled model
  needed a naming discipline on admissible slots for it, and here the
  realizer of a variable already speaks about `fst` and `snd` of the
  variable.
- **Propositions** (`Sound/Basic.lean`, `Sound/Prop.lean`): an observation of
  a semantic proposition has no acceptance (`SoundTy.noAccept`), so its
  only realizer is `bot` (`HasType.eq_bot`) and a semantic proof observes
  only `bot` (`SoundTy.eq_bot`). Proof irrelevance and `unit` η follow,
  and a Π-type into `Prop` accepts nothing (its rows would need outputs
  other than `bot` realizing a proof), so it is in `Prop` again
  (`Sound.forallEDF`).
- **`nat`** (`Sound/Nat.lean`): `natCase`'s branch clauses carry the stage's
  equation, which `IsDefEq.natCase_zero_stage`/`natCase_succ_stage` turn into
  the computed case; the successor ι-rule needs `succ` injectivity, which is
  syntactic (`IsDefEq.succ_inj`).
- **`Y`** (`Sound/Y.lean`): unfolding substitutes the step's realizer into
  the body (`inst_iff`); conversely an observation of the unfolded body
  gathers an observation of `Y A b`, and typing supplies a realizer above it,
  which is a step.
- **`Id` and transport** (`Sound/Id.lean`): transport at `refl` passes the
  observations of the transported term below a realizer, which by
  `SoundTy` is all of them.

## 5. Above soundness

**`Inversion.lean`**: Π-, Σ- and Id-injectivity, fifteen no-confusion
principles, `sort_inv` and `zero_ne_succ`. Each is a **probe**: an
observation of one side at the identity substitution and the `⊥` valuation,
which is admissible for free (`Adm.bot`, since `bot` realizes anything).
Soundness moves it to the other side (`IsDefEq.probe`), and the clause that
observes it there gives back the wanted equations (a `Label.Equiv`), or
does not exist. The probe is the head of a former. The universes have no
head, so a no-confusion statement with a sort probes the other side's
head, and `sort_inv` probes `Type` with a code accepting an acceptance,
which `Prop` rejects. There is no logical relation and no adequacy theorem
anywhere in the development.

**`Consequences.lean`**: type uniqueness, sort uniqueness, the equivalence
of the instrumented and standard judgments, canonical forms (`Value`, the
closed weak-head normal forms), subject reduction and progress for
`WHRed`, and the refutation of definitional UIP: at the `⊥` valuation a
variable of `id true Type Type Type` observes only `bot`, while
`refl true Type` observes its head.

## 6. Axioms

The development is **choice-free**: every one of the eleven guards in
`DomainSemantics.lean` pins `[propext, Quot.sound]`. Case splits on whether
a token is `bot` use the decidable `x = .bot` (`LE.eq_bot`), and the sort
level hidden in a type equality is destructured, not chosen. There are no
`sorry`s and no project axioms.

## What is not claimed

Consistency. `Y` inhabits every type at every sort, which with
`Type : Type` is deliberate. The non-triviality claim is about the
*equational* theory, and `zero_ne_succ_zero` and `not_UIP` are its two
witnesses.

## Appendix. Correspondence with the labelled-shape model

The model this replaces interpreted a term by level-graded shapes carrying
syntactic labels, with function graphs as lists of entries. Each row
below is something it had to build that the observation model gets from
its definitions.

| labelled-shape model | here |
|---|---|
| `Shape n`, level-graded, and the total `TShape` | `Token`, one inductive, no levels |
| `Shape.LE`, `Shape.Compat`, `Shape.join`; graph coverage by lookup (`ShapeFun.Eval`) | `Token.LE` in cut-free form; `join` is a constructor, every two tokens have one |
| internal coherence of graphs, a conjunct of `Shape.WF` | none: a function's observations are its rows, and two rows at one argument join as tokens |
| `TShape.HasType`, typing of shapes by codes, with generators | `Interp` of the type: a type is the set of tokens it accepts |
| `TShape.Named`, hereditary naming, and `Named.defeq` | acceptance keys compared by `Same` |
| directedness (`DirAt`, `SoundDir`), a third field of the soundness induction | none: observations are ideals by construction (`join`, `Interp.le`) |
| stage invariance as the diagonal of `SoundEq` | the same, `SoundEq` along binary `Adm` |
| `CodeAt`, saturation of `SoundTy` at sorts | `SoundTy` alone: `Type` accepts every token |
| the naming discipline on admissible slots, for Σ's η | none: the acceptance clause of Σ reads `fst p` and `snd p` |
| inversion: a label-only approximant read back off the order | the same idea: a head, read back by `Label.Equiv` |
