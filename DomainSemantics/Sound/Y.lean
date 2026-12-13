import DomainSemantics.Sound.Basic

/-! # Soundness: the fixed point -/

namespace DomainSemantics

open Token

/-- One direction of the agreement of two fixed points. -/
theorem Interp.Y_of (hA : Γ ⊢ A ≡ A' : .sort u) (hb : A::Γ ⊢ b ≡ b' : A.lift)
    (hb' : A'::Γ ⊢ b ≡ b' : A'.lift) (eA : SoundEq Γ A A') (eb : SoundEq (A::Γ) b b')
    (h : Adm Δ Γ σ σ' ρ) (hx : Interp Δ σ ρ (.Y A b) x) : Interp Δ σ' ρ (.Y A' b') x := by
  have hΔ := h.ctx
  have hY := (IsDefEq.YDF hA hb hb').subst' hΔ h.stage
  have hAσ := hA.subst' hΔ h.stage
  generalize e : Term.Y A b = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h hY hAσ rfl) (ih₂ h hY hAσ rfl) hx hy
  | Y hT hwT _ hb₀ _ ihw
  have hT' := ((eA.trans eA.symm) h).1 hT
  have h₁ := h.push hA.hasType.1 hY hT hT' hwT
  have hw := hwT.move hΔ ⟨hAσ.defeqDF hY.symm, _, hAσ.symm⟩
  exact .Y ((eA h).1 hT) hw (ihw h hY hAσ rfl) ((eb h₁).1 hb₀)

theorem Sound.YDF (hΓ : ⊢ Γ) (hA : Γ ⊢ A ≡ A' : .sort u) (hb : A::Γ ⊢ b ≡ b' : A.lift)
    (hb' : A'::Γ ⊢ b ≡ b' : A'.lift) (sA : Sound Γ A A' (.sort u))
    (sb : Sound (A::Γ) b b' A.lift) (sb' : Sound (A'::Γ) b b' A'.lift) :
    Sound Γ (.Y A b) (.Y A' b') A := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.Y_of hA hb hb' sA.eq sb.eq h), ?_⟩,
    .of_atom fun {Δ σ ρ} h _ hx hl => ?_⟩
  · exact (·.Y_of hA.symm hb'.symm hb.symm sA.eq.symm sb'.eq.symm h.symm)
  have hΔ := h.ctx
  cases hl with | bot | join => cases hx | Y hT hwT hw hb₀
  have hYσ := (IsDefEq.YDF hA hb hb').hasType.1.subst hΔ h.stage
  have ⟨y, T', hy, hxy, hT', hyT⟩ := sb.ty (h.push hA.hasType.1 hYσ hT hT hwT) hb₀
  have hun := (IsDefEq.Y_unfold₀ hΓ hA.hasType.1 hb.hasType.1).subst hΔ h.stage
  rw [subst_inst, inst_lift_cons] at hun
  refine ⟨y, T', .Y hT hwT hw hy, hxy, Interp.lift'_iff.1 hT', ?_⟩
  exact (lift_subst_cons ▸ hyT).move hΔ ⟨hun, _, (hA.hasType.1.subst hΔ h.stage)⟩

theorem Sound.Y_unfold (sY : Sound Γ (.Y A b) (.Y A b) A)
    (sinst : Sound Γ (b.inst (.Y A b)) (b.inst (.Y A b)) A) :
    Sound Γ (.Y A b) (b.inst (.Y A b)) A := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_), fun hx => ?_⟩) sinst.eq, sY.ty⟩
  · cases hx with | bot | join => cases ha | Y _ _ hw hb
    exact (Interp.inst_iff h.ctx h.wf).2 ⟨_, hw, hb⟩
  have ⟨w, hw, hb⟩ := (Interp.inst_iff h.ctx h.wf).1 hx
  have ⟨w', T, hw', hww, hT, hwT⟩ := sY.ty h hw
  exact .Y hT hwT hw' (hb.mono h.ctx (Valuation.LE.push (fun i => .refl h.ctx (h.wf i)) hww))
