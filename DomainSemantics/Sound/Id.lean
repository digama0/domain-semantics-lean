import DomainSemantics.Sound.Basic

/-! # Soundness: identity types and transport -/

namespace DomainSemantics

open Token

/-! ## Identity types -/

/-- One direction of the agreement of two identity types. -/
theorem Interp.id_of (hA : Γ ⊢ A ≡ A' : .sort u) (ha : Γ ⊢ a ≡ a' : A) (hb : Γ ⊢ b ≡ b' : A)
    (h : Adm Δ Γ σ σ' ρ) (hx : Interp Δ σ ρ (.id r A a b) x) :
    Interp Δ σ' ρ (.id r A' a' b') x := by
  have hΔ := h.ctx
  have hAσ := hA.subst' hΔ h.stage
  have haσ := ha.subst' hΔ h.stage
  have hbσ := hb.subst' hΔ h.stage
  generalize e : Term.id r A a b = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h hAσ haσ hbσ rfl) (ih₂ h hAσ haσ hbσ rfl) hx hy
  | id el => exact .id (el.trans hΔ (.id hAσ haσ hbσ))
  | id_refl s he e
  have hr := (IsDefEq.idDF (r := true) hAσ.hasType.1 haσ.hasType.1 he).defeqDF (.reflDF₀ hΔ haσ)
  have he' := hAσ.defeqDF (haσ.symm.trans (he.trans hbσ))
  exact .id_refl (s.trans ⟨hr, _, .idDF hAσ haσ hbσ⟩) he' e

theorem Interp.id_noAccept (h : Interp Δ σ ρ (.id false A a b) x) : x.NoAccept := by
  generalize e : Term.id false A a b = t at h
  induction h with cases e
  | bot | id => trivial
  | join _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ rfl, ih₂ rfl⟩

theorem Sound.idDF (hA : Γ ⊢ A ≡ A' : .sort u) (ha : Γ ⊢ a ≡ a' : A) (hb : Γ ⊢ b ≡ b' : A) :
    Sound Γ (.id r A a b) (.id r A' a' b') (.sort r) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.id_of hA ha hb h), ?_⟩, ?_⟩
  · exact (·.id_of hA.symm (hA.defeqDF ha.symm) (hA.defeqDF hb.symm) h.symm)
  have ht := (IsDefEq.idDF (r := r) hA ha hb).hasType.1
  cases r with
  | true => exact .type ht
  | false => exact .prop ht fun _ _ hx => hx.id_noAccept

theorem Interp.refl_of (hx : Interp Δ σ ρ (.refl r a) x) : Interp Δ σ' ρ' (.refl r a') x := by
  generalize e : Term.refl r a = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ rfl) (ih₂ rfl) hx hy
  | refl el => exact .refl el

theorem Sound.reflDF (hΓ : ⊢ Γ) (ha : Γ ⊢ a ≡ a' : A) :
    Sound Γ (.refl r a) (.refl r a') (.id r A a a) := by
  refine ⟨fun _ _ _ _ _ _ => ⟨(·.refl_of), (·.refl_of)⟩, .of_atom fun {_ σ ρ} h _ hx hl => ?_⟩
  cases hl with | bot | join => cases hx | refl el
  have hΔ := h.ctx
  have hr := (IsDefEq.reflDF₀ (r := true) hΓ ha).hasType.1.subst hΔ h.stage
  have haσ := ha.hasType.1.subst hΔ h.stage
  have hT : Interp _ σ ρ _ _ := .id_refl (Same.refl hΔ hr) haσ (.refl hΔ (.head trivial))
  exact ⟨_, _, .refl (.refl trivial), .head el, hT, .accept (.refl hΔ (.accept hr (.head trivial)))⟩

/-! ## Transport -/

/-- One direction of the agreement of two transports. -/
theorem Interp.tr_of (hA : Γ ⊢ A : .sort u) (hb : Γ ⊢ b ≡ b' : A)
    (hCb : Γ ⊢ C.inst b ≡ C'.inst b' : .sort v)
    (htr : Γ ⊢ .tr r A a b C X H ≡ .tr r' A' a' b' C' X' H' : C.inst b)
    (eA : SoundEq Γ A A) (tb : SoundTy Γ b A) (eb : SoundEq Γ b b') (eC : SoundEq (A::Γ) C C')
    (eX : SoundEq Γ X X') (h : Adm Δ Γ σ σ' ρ) (hy : Interp Δ σ ρ (.tr r A a b C X H) y) :
    Interp Δ σ' ρ (.tr r' A' a' b' C' X' H') y := by
  have hΔ := h.ctx
  have hCσ := hCb.subst' hΔ h.stage
  have htrσ := htr.subst' hΔ h.stage
  rw [subst_inst, inst_lift_cons, subst_inst, inst_lift_cons] at hCσ
  rw [subst_inst, inst_lift_cons] at htrσ
  generalize e : Term.tr r A a b C X H = t at hy
  induction hy with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h hCσ htrσ rfl) (ih₂ h hCσ htrσ rfl) hx hy
  | tr hX hn hC hwT hyw
  have ⟨n', T, hn', hnn, hT, hnT⟩ := tb h.left hn
  have h₁ := h.push hA (hb.subst' hΔ h.stage) hT ((eA h).1 hT) hnT
  have hρ := (Valuation.LE.push (fun i => .refl hΔ (h.wf i)) hnn :)
  have hC' := (eC h₁).1 (hC.mono hΔ hρ)
  exact .tr ((eX h).1 hX) ((eb h).1 hn') hC' (hwT.move hΔ ⟨hCσ.defeqDF htrσ.symm, _, hCσ.symm⟩) hyw

theorem Sound.trDF (hΓ : ⊢ Γ) (hA : Γ ⊢ A ≡ A' : .sort u) (hb : Γ ⊢ b ≡ b' : A)
    (hCb : Γ ⊢ C.inst b ≡ C'.inst b' : .sort v)
    (htr : Γ ⊢ .tr r A a b C X H ≡ .tr r A' a' b' C' X' H' : C.inst b)
    (sA : Sound Γ A A' (.sort u)) (sb : Sound Γ b b' A) (sC : Sound (A::Γ) C C' (.sort v))
    (sC' : Sound (A'::Γ) C C' (.sort v)) (sX : Sound Γ X X' (C.inst a)) :
    Sound Γ (.tr r A a b C X H) (.tr r A' a' b' C' X' H') (C.inst b) := by
  have eA := sA.eq.trans sA.eq.symm
  have eA' := sA.eq.symm.trans sA.eq
  have tb' := (SoundTy.of_eq hΓ hb sb.eq sb.ty).of_tyEq hA sA.eq (hb.hasType.2)
  refine ⟨fun _ _ _ _ h _ => ⟨(·.tr_of hA.hasType.1 hb hCb htr eA sb.ty sb.eq sC.eq sX.eq h), ?_⟩,
    .of_atom fun h _ hx hl => ?_⟩
  · exact (·.tr_of hA.hasType.2 (hA.defeqDF hb.symm) hCb.symm (hCb.defeqDF htr.symm) eA' tb'
      sb.eq.symm sC'.eq.symm sX.eq.symm h.symm)
  cases hl with | bot | join => cases hx | tr hX hn hC hwT hyw
  have hT := (Interp.inst_iff h.ctx h.wf).2 ⟨_, hn, hC⟩
  refine ⟨_, _, .tr hX hn hC hwT (.refl h.ctx hwT.wf), hyw, hT, ?_⟩
  rw [subst_inst, inst_lift_cons]; exact hwT

theorem Sound.tr_refl (htr : Γ ⊢ .tr r A a a C X (.refl r a) ≡ X : C.inst a)
    (str : Sound Γ (.tr r A a a C X (.refl r a)) (.tr r A a a C X (.refl r a)) (C.inst a))
    (sX : Sound Γ X X (C.inst a)) : Sound Γ (.tr r A a a C X (.refl r a)) X (C.inst a) := by
  refine ⟨.of_diag (fun h => ⟨fun hy => ?_, fun hy => ?_⟩) sX.eq, str.ty⟩
  · generalize e : Term.tr r A a a C X (.refl r a) = t at hy
    induction hy with cases e
    | bot => exact .bot
    | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
    | tr hX _ _ _ hyw => exact hX.le h.ctx hyw
  have ⟨w, T, hw, hyw, hT, hwT⟩ := sX.ty h hy
  have ⟨n, hn, hC⟩ := (Interp.inst_iff h.ctx h.wf).1 hT
  have htrσ := htr.subst h.ctx h.stage
  rw [subst_inst, inst_lift_cons] at htrσ hwT
  exact .tr hw hn hC (hwT.move h.ctx ⟨htrσ, htrσ.isType h.ctx⟩) hyw
