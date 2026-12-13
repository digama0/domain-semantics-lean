import DomainSemantics.Interp

/-! # Semantic judgements

Admissible valuations and the semantic judgements (`observations.tex`, Definitions 6.1 and
6.3). An admissible valuation of `Γ` at the stage `Δ` is a substitution `σ` typing `Γ` at `Δ`
and a token valuation `ρ` whose tokens realize the substituted variables. Admissibility is
binary, like `Ctx.SubstEq`: two terms agree (`SoundEq`) when they have the same observations
along an admissible valuation of two definitionally equal substitutions, and a term is
semantically typed (`SoundTy`) when, at an admissible valuation, each of its observations is
below one of its observations that realizes it.

The syntax has one sort of terms, so the note's three semantic judgements become one: `Sound Γ t
t' A` is agreement of `t` and `t'` and semantic typing of `t` (of `t'` too, by
`SoundTy.of_eq`). -/

namespace DomainSemantics

open Token

/-- An admissible valuation of `Γ` at `Δ`, along two definitionally equal substitutions `σ`
and `σ'` typing `Γ` at `Δ`: each `ρ i` realizes `σ i` at an observation of the type of the
`i`th variable that it has at both substitutions. A single admissible valuation is the diagonal
`Adm Δ Γ σ σ ρ`. -/
structure Adm (Δ Γ : List Term) (σ σ' : Subst) (ρ : Valuation) : Prop where
  ctx : ⊢ Δ
  stage : Ctx.SubstEq Δ σ σ' Γ
  wf : ρ.WF Δ
  lookup : ∀ {i A}, Lookup Γ i A →
    ∃ T, Interp Δ σ ρ A T ∧ Interp Δ σ' ρ A T ∧ HasType Δ (σ i) (A.subst σ) (ρ i) T

/-- The realizer of a variable at the other substitution. -/
theorem Adm.lookup_r (h : Adm Δ Γ σ σ' ρ) (hl : Lookup Γ i A) :
    ∃ T, Interp Δ σ ρ A T ∧ Interp Δ σ' ρ A T ∧ HasType Δ (σ' i) (A.subst σ') (ρ i) T :=
  have ⟨T, h₁, h₂, hT⟩ := h.lookup hl
  have ⟨_, hA⟩ := h.stage.wf.lookup hl
  have hAA := hA.subst' h.ctx h.stage
  ⟨T, h₁, h₂, hT.move h.ctx ⟨.defeqDF hAA (h.stage.lookup hl).symm, _, hAA.symm⟩⟩

theorem Adm.symm (h : Adm Δ Γ σ σ' ρ) : Adm Δ Γ σ' σ ρ :=
  ⟨h.ctx, h.stage.symm h.ctx, h.wf, fun hl =>
    have ⟨T, h₁, h₂, hT⟩ := h.lookup_r hl
    ⟨T, h₂, h₁, hT⟩⟩

theorem Adm.left (h : Adm Δ Γ σ σ' ρ) : Adm Δ Γ σ σ ρ :=
  ⟨h.ctx, h.stage.left, h.wf, fun hl => have ⟨T, h₁, _, hT⟩ := h.lookup hl; ⟨T, h₁, h₁, hT⟩⟩

theorem Adm.right (h : Adm Δ Γ σ σ' ρ) : Adm Δ Γ σ' σ' ρ := h.symm.left

/-- Agreement: the two terms have the same observations along an admissible valuation. -/
def SoundEq (Γ : List Term) (t t' : Term) : Prop :=
  ∀ {{Δ σ σ' ρ}}, Adm Δ Γ σ σ' ρ → ∀ {x}, Interp Δ σ ρ t x ↔ Interp Δ σ' ρ t' x

/-- Semantic typing: every observation of `t` is below an observation of `t` that realizes
`t[σ] : A[σ]` at an observation of `A`. -/
def SoundTy (Γ : List Term) (t A : Term) : Prop :=
  ∀ {{Δ σ ρ}}, Adm Δ Γ σ σ ρ → ∀ {x}, Interp Δ σ ρ t x →
    ∃ y T, Interp Δ σ ρ t y ∧ Token.LE Δ x y ∧ Interp Δ σ ρ A T ∧
      HasType Δ (t.subst σ) (A.subst σ) y T

theorem SoundEq.symm (h : SoundEq Γ t t') : SoundEq Γ t' t := fun _ _ _ _ hA _ => (h hA.symm).symm

theorem SoundEq.trans (h : SoundEq Γ t t') (h' : SoundEq Γ t' t'') : SoundEq Γ t t'' :=
  fun _ _ _ _ hA _ => (h hA.left).trans (h' hA)

/-- Semantic typing moves along agreement of definitionally equal terms. -/
theorem SoundTy.of_eq (hΓ : ⊢ Γ) (hs : Γ ⊢ t ≡ t' : A) (he : SoundEq Γ t t')
    (h : SoundTy Γ t A) : SoundTy Γ t' A := fun _ _ _ hA _ hx => by
  have ⟨y, T, hy, hxy, hT, hyT⟩ := h hA ((he hA).2 hx)
  have ⟨_, hAty⟩ := hs.isType hΓ
  have s : Same _ _ _ _ _ := ⟨(hs.subst hA.ctx hA.stage).symm, _, hAty.subst hA.ctx hA.stage⟩
  exact ⟨y, T, (he hA).1 hy, hxy, hT, hyT.move hA.ctx s⟩

/-- The semantic judgement: `t` and `t'` agree, and `t` is semantically typed. -/
structure Sound (Γ : List Term) (t t' A : Term) : Prop where
  eq : SoundEq Γ t t'
  ty : SoundTy Γ t A
