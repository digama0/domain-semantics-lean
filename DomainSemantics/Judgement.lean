import DomainSemantics.Interp

/-! # Semantic judgements

Admissible valuations and the semantic judgements (`observations.tex`, Definitions 6.1 and
6.3). An admissible valuation of `Γ` at the stage `Δ` is a substitution `σ` typing `Γ` at `Δ`
and a token valuation `ρ` whose tokens realize the substituted variables. Two terms agree
(`SoundEq`) when they have the same observations at definitionally equal admissible
substitutions, and a term is semantically typed (`SoundTy`) when each of its observations is
below one of its observations that realizes it.

The syntax has one sort of terms, so the note's three semantic judgements become one: `Sound Γ t
t' A` is agreement of `t` and `t'` and semantic typing of `t` (of `t'` too, by
`SoundTy.of_eq`). -/

namespace DomainSemantics

open Token

/-- An admissible valuation of `Γ` at `Δ`: `σ` types `Γ` at `Δ`, and each `ρ i` realizes `σ i`
at an observation of the type of the `i`th variable. -/
structure Adm (Δ Γ : List Term) (σ : Subst) (ρ : Valuation) : Prop where
  ctx : ⊢ Δ
  stage : Ctx.SubstEq Δ σ σ Γ
  wf : ρ.WF Δ
  lookupCanon : ∀ {i A}, Lookup Γ i A → ∃ T, Interp Δ σ ρ A T ∧ HasType Δ (σ i) (A.subst σ) (ρ i) T

/-- The two terms have the same observations at every admissible valuation. -/
def SoundEqAt (Γ : List Term) (t t' : Term) : Prop :=
  ∀ {{Δ σ ρ}}, Adm Δ Γ σ ρ → ∀ {x}, Interp Δ σ ρ t x ↔ Interp Δ σ ρ t' x

/-- Agreement: the two terms have the same observations at definitionally equal admissible
substitutions. -/
def SoundEq (Γ : List Term) (t t' : Term) : Prop :=
  ∀ {{Δ σ σ₂ ρ}}, Adm Δ Γ σ ρ → Adm Δ Γ σ₂ ρ → Ctx.SubstEq Δ σ σ₂ Γ →
    ∀ {x}, Interp Δ σ ρ t x ↔ Interp Δ σ₂ ρ t' x

/-- Semantic typing: every observation of `t` is below an observation of `t` that realizes
`t[σ] : A[σ]` at an observation of `A`. -/
def SoundTy (Γ : List Term) (t A : Term) : Prop :=
  ∀ {{Δ σ ρ}}, Adm Δ Γ σ ρ → ∀ {x}, Interp Δ σ ρ t x →
    ∃ y T, Interp Δ σ ρ t y ∧ Token.LE Δ x y ∧ Interp Δ σ ρ A T ∧
      HasType Δ (t.subst σ) (A.subst σ) y T

theorem SoundEq.diag (h : SoundEq Γ t t') : SoundEqAt Γ t t' := fun _ _ _ hA => h hA hA hA.stage

theorem SoundEq.symm (h : SoundEq Γ t t') : SoundEq Γ t' t :=
  fun _ _ _ _ hA hA₂ W _ => (h hA₂ hA (W.symm hA.ctx)).symm

theorem SoundEq.trans (h : SoundEq Γ t t') (h' : SoundEq Γ t' t'') : SoundEq Γ t t'' :=
  fun _ _ _ _ hA hA₂ W _ => (h hA hA hA.stage).trans (h' hA hA₂ W)

/-- Semantic typing moves along agreement of definitionally equal terms. -/
theorem SoundTy.of_eq (hΓ : ⊢ Γ) (hs : Γ ⊢ t ≡ t' : A) (he : SoundEqAt Γ t t')
    (h : SoundTy Γ t A) : SoundTy Γ t' A := fun _ _ _ hA _ hx => by
  have ⟨y, T, hy, hxy, hT, hyT⟩ := h hA ((he hA).2 hx)
  have ⟨_, hAty⟩ := hs.isType hΓ
  have s : Same _ _ _ _ _ := ⟨(hs.subst hA.ctx hA.stage).symm, _, hAty.subst hA.ctx hA.stage⟩
  exact ⟨y, T, (he hA).1 hy, hxy, hT, hyT.move hA.ctx s⟩

/-- The semantic judgement: `t` and `t'` agree, and `t` is semantically typed. -/
structure Sound (Γ : List Term) (t t' A : Term) : Prop where
  eq : SoundEq Γ t t'
  ty : SoundTy Γ t A
