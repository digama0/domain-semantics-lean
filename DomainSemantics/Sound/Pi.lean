import DomainSemantics.Sound.Basic

/-! # Soundness: Π-types -/

namespace DomainSemantics

open Token

/-- The components of a binder former, substituted on both sides. -/
theorem binder_subst (hΔ : ⊢ Δ) (W : Ctx.SubstEq Δ σ σ' Γ) (hA : Γ ⊢ A ≡ A' : .sort u)
    (hB : A::Γ ⊢ B ≡ B' : .sort v) (hB' : A'::Γ ⊢ B ≡ B' : .sort v) :
    Δ ⊢ A.subst σ ≡ A'.subst σ' : .sort u ∧
    A.subst σ::Δ ⊢ B.subst σ.lift ≡ B'.subst σ'.lift : .sort v ∧
    A'.subst σ'::Δ ⊢ B.subst σ.lift ≡ B'.subst σ'.lift : .sort v := by
  have hA₁ := hA.subst' hΔ W
  refine ⟨hA₁, ?_, ?_⟩
  · exact hB.subst' (Γ₀ := _ :: Δ) ⟨hΔ, _, hA₁.hasType.1⟩ (W.lift hA.hasType.1 hA₁.hasType.1)
  · exact hB'.subst' (Γ₀ := _ :: Δ) ⟨hΔ, _, hA₁.hasType.2⟩ <|
      W.lift_at hA.hasType.2 hA₁.hasType.2 (hA.substEq' hΔ W).2.1

/-- One direction of the agreement of two Π-types. -/
theorem Interp.forallE_of (hA : Γ ⊢ A ≡ A' : .sort u) (hB : A::Γ ⊢ B ≡ B' : .sort v)
    (hB' : A'::Γ ⊢ B ≡ B' : .sort v) (eA : SoundEq Γ A A') (eB : SoundEq (A::Γ) B B')
    (h : Adm Δ Γ σ σ' ρ) (hx : Interp Δ σ ρ (.forallE A B) x) :
    Interp Δ σ' ρ (.forallE A' B') x := by
  generalize e : Term.forallE A B = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | forallE el =>
    have ⟨hA₁, hB₁, hB₂⟩ := binder_subst h.ctx h.stage hA hB hB'
    exact .forallE (el.trans h.ctx (.forallE hA₁ hB₁ hB₂))
  | forallE_accept s hT hw hT' hv hne e
  have ⟨hA₁, hB₁, hB₂⟩ := binder_subst h.ctx h.stage hA hB hB'
  have ⟨hu, hw', hv'⟩ := e.1.wf.2.rows_inv hne
  have h' := h.push hA.hasType.1 hu hT ((eA h.right).2 ((eA h).1 hT)) hw
  have hBB := hB.subst' h.ctx h'.stage
  have hf := s.symm.1.hasType.1
  have happ := inst_lift_cons ▸ IsDefEq.appDF₀ h.ctx hf hu
  refine .forallE_accept (s.trans ⟨hf, _, .forallEDF hA₁ hB₁ hB₂⟩) ((eA h).1 hT)
    (hw.move h.ctx ⟨.defeqDF hA₁ hu, _, hA₁.symm⟩) ((eB h').1 hT')
    (hv.move h.ctx ⟨.defeqDF hBB happ, _, hBB.symm⟩) hne (e.trans h.ctx ?_)
  exact ⟨.rows ⟨hu, _, hA₁⟩ (.refl h.ctx hw') (.refl h.ctx hv'),
    .rows ⟨.defeqDF hA₁ hu, _, hA₁.symm⟩ (.refl h.ctx hw') (.refl h.ctx hv')⟩

theorem Sound.forallEDF (hA : Γ ⊢ A ≡ A' : .sort u) (hB : A::Γ ⊢ B ≡ B' : .sort v)
    (hB' : A'::Γ ⊢ B ≡ B' : .sort v) (sA : Sound Γ A A' (.sort u))
    (sB : Sound (A::Γ) B B' (.sort v)) (sB' : Sound (A'::Γ) B B' (.sort v)) :
    Sound Γ (.forallE A B) (.forallE A' B') (.sort v) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.forallE_of hA hB hB' sA.eq sB.eq h), ?_⟩, ?_⟩
  · exact (·.forallE_of hA.symm hB'.symm hB.symm sA.eq.symm sB'.eq.symm h.symm)
  have ht := (IsDefEq.forallEDF hA hB hB').hasType.1
  cases v with | true => exact .type ht | false
  refine .prop ht fun h _ hx => ?_
  generalize e : Term.forallE A B = t at hx
  induction hx with cases e
  | bot | forallE => trivial
  | join _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ h rfl, ih₂ h rfl⟩
  | forallE_accept _ hT hw hT' hv hne e
  have ⟨hu, _⟩ := e.1.wf.2.rows_inv hne
  exact hne (hv.eq_bot (sB.ty.noAccept (h.push hA.hasType.1 hu hT hT hw) hT'))
