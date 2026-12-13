import DomainSemantics.Interp

/-! # Semantic judgements

Valuations, related valuations, and the semantic judgements (`observations.tex`, Definitions 6.1
and 6.3). A valuation of `Γ` at the stage `Δ` is a substitution `σ` typing `Γ` at `Δ` and a token
environment `ρ` whose tokens realize the substituted variables. Two terms agree when they have the
same observations at related valuations, and a term is semantically typed when each of its
observations is below one of its observations that realizes it.

The syntax has one sort of terms, so the note's three semantic judgements become one: `SemEq Γ t t'
A` is the syntactic judgement `Γ ⊢ t ≡ t' : A` together with agreement of `t` and `t'` and semantic
typing of `t` (of `t'` too, by `SemTy.of_agree`). -/

namespace DomainSemantics

open Token

/-- `x` realizes `t : A[σ]` in the interpretation of `A` at `(σ, ρ)`. -/
def Realizes (Δ : List Term) (σ : Subst) (ρ : Env) (A t : Term) (x : Token) : Prop :=
  ∃ T, Interp Δ σ ρ A T ∧ HasType Δ t (A.subst σ) x T

/-- A valuation of `Γ` at `Δ`: `σ` types `Γ` at `Δ`, and each `ρ i` realizes `σ i` at the type
of the `i`th variable. -/
structure Val (Δ Γ : List Term) (σ : Subst) (ρ : Env) : Prop where
  ctx : ⊢ Δ
  subst : Ctx.SubstEq Δ σ σ Γ
  wf : Env.WF Δ ρ
  real : ∀ {i A}, Lookup Γ i A → Realizes Δ σ ρ A (σ i) (ρ i)

/-- Related valuations: definitionally equal substitutions and equivalent tokens. -/
structure Val.Rel (Δ Γ : List Term) (σ : Subst) (ρ : Env) (τ : Subst) (ρ' : Env) : Prop where
  left : Val Δ Γ σ ρ
  right : Val Δ Γ τ ρ'
  subst : Ctx.SubstEq Δ σ τ Γ
  env : ∀ i, Token.Equiv Δ (ρ i) (ρ' i)

theorem Val.Rel.refl (h : Val Δ Γ σ ρ) : Val.Rel Δ Γ σ ρ σ ρ :=
  ⟨h, h, h.subst, fun i => .refl h.ctx (h.wf i)⟩

theorem Val.Rel.symm (h : Val.Rel Δ Γ σ ρ τ ρ') : Val.Rel Δ Γ τ ρ' σ ρ :=
  ⟨h.right, h.left, h.subst.symm h.left.ctx, fun i => (h.env i).symm⟩

/-- `t` and `t'` have the same observations at related valuations. -/
def Agree (Γ : List Term) (t t' : Term) : Prop :=
  ∀ {Δ σ ρ τ ρ'}, Val.Rel Δ Γ σ ρ τ ρ' → ∀ {x}, Interp Δ σ ρ t x ↔ Interp Δ τ ρ' t' x

theorem Agree.symm (h : Agree Γ t t') : Agree Γ t' t := fun r => (h r.symm).symm

theorem Agree.trans (h₁ : Agree Γ t₁ t₂) (h₂ : Agree Γ t₂ t₃) : Agree Γ t₁ t₃ :=
  fun r => (h₁ r).trans (h₂ (.refl r.right))

/-- Semantic typing: every observation of `t` is below an observation of `t` that realizes
`t[σ] : A[σ]`. -/
def SemTy (Γ : List Term) (t A : Term) : Prop :=
  ∀ {Δ σ ρ}, Val Δ Γ σ ρ → ∀ {x}, Interp Δ σ ρ t x →
    ∃ y, Interp Δ σ ρ t y ∧ Token.LE Δ x y ∧ Realizes Δ σ ρ A (t.subst σ) y

/-- Semantic typing moves along agreement of definitionally equal terms. -/
theorem SemTy.of_agree (hΓ : ⊢ Γ) (h : Γ ⊢ t ≡ t' : A) (ha : Agree Γ t t') (ht : SemTy Γ t A) :
    SemTy Γ t' A := fun hv _ hx => by
  have ⟨y, hy, hxy, T, hT, hyT⟩ := ht hv ((ha (.refl hv)).2 hx)
  have ⟨_, hA⟩ := h.isType hΓ
  have s : Same _ _ _ _ _ := ⟨(h.subst hv.ctx hv.subst).symm, _, hA.subst hv.ctx hv.subst⟩
  exact ⟨y, (ha (.refl hv)).1 hy, hxy, T, hT, hyT.move hv.ctx s⟩

/-- The semantic judgement: `Γ ⊢ t ≡ t' : A`, with `t` and `t'` agreeing and `t` semantically
typed. -/
structure SemEq (Γ : List Term) (t t' A : Term) : Prop where
  defeq : Γ ⊢ t ≡ t' : A
  agree : Agree Γ t t'
  ty : SemTy Γ t A

theorem SemEq.symm (hΓ : ⊢ Γ) (h : SemEq Γ t t' A) : SemEq Γ t' t A :=
  ⟨h.defeq.symm, Agree.symm h.agree, SemTy.of_agree hΓ h.defeq h.agree h.ty⟩
