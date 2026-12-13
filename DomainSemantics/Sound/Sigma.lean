import DomainSemantics.Sound.Pi

/-! # Soundness: Σ-types -/

namespace DomainSemantics

open Token

/-- One direction of the agreement of two Σ-types. -/
theorem Interp.sigma_of (hA : Γ ⊢ A ≡ A' : .sort u) (hB : A::Γ ⊢ B ≡ B' : .sort v)
    (hB' : A'::Γ ⊢ B ≡ B' : .sort v) (eA : SoundEq Γ A A') (eB : SoundEq (A::Γ) B B')
    (h : Adm Δ Γ σ σ' ρ) (hx : Interp Δ σ ρ (.sigma A B) x) :
    Interp Δ σ' ρ (.sigma A' B') x := by
  generalize e : Term.sigma A B = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | sigma el =>
    have ⟨hA₁, hB₁, hB₂⟩ := binder_subst h.ctx h.stage hA hB hB'
    exact .sigma (el.trans h.ctx (.sigma hA₁ hB₁ hB₂))
  | sigma_accept s hT hw hT' hv e
  have ⟨hA₁, hB₁, hB₂⟩ := binder_subst h.ctx h.stage hA hB hB'
  have hp := s.symm.1.hasType.1
  have hfst := IsDefEq.fstDF₀ h.ctx hp
  have h' := h.push hA.hasType.1 hfst hT ((eA h.right).2 ((eA h).1 hT)) hw
  have hBB := hB.subst' h.ctx h'.stage
  have hsnd := inst_lift_cons ▸ IsDefEq.sndDF₀ h.ctx hp
  refine .sigma_accept (s.trans ⟨hp, _, .sigmaDF hA₁ hB₁ hB₂⟩) ((eA h).1 hT)
    (hw.move h.ctx ⟨.defeqDF hA₁ hfst, _, hA₁.symm⟩) ((eB h').1 hT') ?_ e
  exact hv.move h.ctx ⟨.defeqDF hBB hsnd, _, hBB.symm⟩

theorem Sound.sigmaDF (hA : Γ ⊢ A ≡ A' : .sort u) (hB : A::Γ ⊢ B ≡ B' : .sort v)
    (hB' : A'::Γ ⊢ B ≡ B' : .sort v) (sA : Sound Γ A A' (.sort u))
    (sB : Sound (A::Γ) B B' (.sort v)) (sB' : Sound (A'::Γ) B B' (.sort v)) :
    Sound Γ (.sigma A B) (.sigma A' B') .type := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.sigma_of hA hB hB' sA.eq sB.eq h), ?_⟩, ?_⟩
  · exact (·.sigma_of hA.symm hB'.symm hB.symm sA.eq.symm sB'.eq.symm h.symm)
  exact .type (IsDefEq.sigmaDF hA hB hB').hasType.1

/-! ## Components -/

namespace Interp

theorem pair_lefts (hΔ : ⊢ Δ) (ha : Interp Δ σ ρ a w) :
    Interp Δ σ ρ (.pair A B a b) (lefts w) := by
  induction w with
  | bot => exact .bot
  | join w₁ w₂ ih₁ ih₂ =>
    have hj := ha.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt lefts_eq_bot.1 e₁) (mt lefts_eq_bot.1 e₂)
    · exact ha.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact ha.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .pair_left ha trivial

theorem pair_rights (hΔ : ⊢ Δ) (hb : Interp Δ σ ρ b v) :
    Interp Δ σ ρ (.pair A B a b) (rights v) := by
  induction v with
  | bot => exact .bot
  | join v₁ v₂ ih₁ ih₂ =>
    have hj := hb.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt rights_eq_bot.1 e₁) (mt rights_eq_bot.1 e₂)
    · exact hb.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact hb.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .pair_right hb trivial

theorem fst_lefts (hΔ : ⊢ Δ) (h : Interp Δ σ ρ p (lefts w)) : Interp Δ σ ρ (.fst p) w := by
  induction w with
  | bot => exact .bot
  | join w₁ w₂ ih₁ ih₂ =>
    have hj := h.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt (lefts_eq_bot.2 ·) e₁) (mt (lefts_eq_bot.2 ·) e₂)
    · exact h.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact h.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .fst h

theorem snd_rights (hΔ : ⊢ Δ) (h : Interp Δ σ ρ p (rights v)) : Interp Δ σ ρ (.snd p) v := by
  induction v with
  | bot => exact .bot
  | join v₁ v₂ ih₁ ih₂ =>
    have hj := h.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt (rights_eq_bot.2 ·) e₁) (mt (rights_eq_bot.2 ·) e₂)
    · exact h.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact h.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .snd h

/-- An acceptance in an observation of a Σ-type is as in `sigma_accept`. -/
theorem sigma_accept_inv (hΔ : ⊢ Δ) (hT : Interp Δ σ ρ (.sigma A B) T)
    (hl : LE Δ (.accept P t x) T) :
    ∃ g w v T₀ T', Same Δ P t (.sigma (A.subst σ) (B.subst σ.lift)) g ∧
      Equiv Δ x (Token.sup (lefts w) (rights v)) ∧ Interp Δ σ ρ A T₀ ∧
      HasType Δ (.fst g) (A.subst σ) w T₀ ∧ Interp Δ (σ.cons (.fst g)) (ρ.push w) B T' ∧
      HasType Δ (.snd g) (B.subst (σ.cons (.fst g))) v T' := by
  generalize e : Term.sigma A B = A₀ at hT
  induction hT with cases e
  | bot => cases hl.eq_bot
  | join _ _ _ _ ih₁ ih₂ => exact (hl.atomic_join (by trivial)).elim (ih₁ · rfl) (ih₂ · rfl)
  | sigma => cases hl
  | sigma_accept s hT₀ hw hT' hv e
  let .accept s' b₁ b₂ := hl
  exact ⟨_, _, _, _, _, s'.trans s, Equiv.trans hΔ ⟨b₁, b₂⟩ e, hT₀, hw, hT', hv⟩

/-- One direction of the agreement of two pairs. -/
theorem pair_of (ea : SoundEq Γ a a') (eb : SoundEq Γ b b') (h : Adm Δ Γ σ σ' ρ)
    (hx : Interp Δ σ ρ (.pair A B a b) x) : Interp Δ σ' ρ (.pair A' B' a' b') x := by
  generalize e : Term.pair A B a b = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | pair_left hx ha => exact .pair_left ((ea h).1 hx) ha
  | pair_right hx ha => exact .pair_right ((eb h).1 hx) ha

end Interp

/-- An atomic observation of a semantically typed pair is below an accepted pair of
projections. -/
theorem SoundTy.sigma_atom (tp : SoundTy Γ p (.sigma A B)) (h : Adm Δ Γ σ σ ρ)
    (hx : Interp Δ σ ρ p x) (ha : x.Atomic) :
    ∃ g w v T₀ T', x.LE Δ (sup (lefts w) (rights v)) ∧
      Interp Δ σ ρ p (sup (lefts w) (rights v)) ∧
      Same Δ (.sigma (A.subst σ) (B.subst σ.lift)) (p.subst σ)
        (.sigma (A.subst σ) (B.subst σ.lift)) g ∧
      Interp Δ σ ρ A T₀ ∧ HasType Δ (.fst g) (A.subst σ) w T₀ ∧
      Interp Δ (σ.cons (.fst g)) (ρ.push w) B T' ∧
      HasType Δ (.snd g) (B.subst (σ.cons (.fst g))) v T' :=
  have ⟨_, _, hY, hxY, hT, hYT⟩ := tp h hx
  have ⟨_, hl, hxc, hcY⟩ := hYT.atom h.ctx ha hxY
  have ⟨g, w, v, T₀, T', s, ec, rest⟩ := hT.sigma_accept_inv h.ctx hl
  ⟨g, w, v, T₀, T', hxc.trans h.ctx ec.1, hY.le h.ctx (ec.2.trans h.ctx hcY), s, rest⟩

/-! ## Pairs -/

theorem Sound.pairDF (hΓ : ⊢ Γ) (hA : Γ ⊢ A : .sort u) (hB : A::Γ ⊢ B : .sort v)
    (ha : Γ ⊢ a : A) (hb : Γ ⊢ b : B.inst a) (sB : Sound (A::Γ) B B (.sort v))
    (sa : Sound Γ a a' A) (sb : Sound Γ b b' (B.inst a)) :
    Sound Γ (.pair A B a b) (.pair A' B' a' b') (.sigma A B) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.pair_of sa.eq sb.eq h), (·.pair_of sa.eq.symm sb.eq.symm h.symm)⟩,
    .of_atom fun {Δ σ ρ} h _ hx hl => ?_⟩
  have hΔ := h.ctx
  have hp := (IsDefEq.pairDF₀ hΓ hA hB ha hb).hasType.1.subst hΔ h.stage
  have hfst := (IsDefEq.pair_fst₀ hΓ hB ha hb).subst hΔ h.stage
  have hsnd := (IsDefEq.pair_snd₀ hΓ hB ha hb).subst hΔ h.stage
  rw [subst_inst, inst_lift_cons] at hsnd
  -- the realizer `lefts w ⊔ rights v` from realizers of the components
  have key {w v T T'} (hw : Interp Δ σ ρ a w) (hT : Interp Δ σ ρ A T)
      (hwT : HasType Δ (a.subst σ) (A.subst σ) w T) (hv : Interp Δ σ ρ b v)
      (hB' : Interp Δ (σ.cons (a.subst σ)) (ρ.push w) B T')
      (hvT : HasType Δ (b.subst σ) (B.subst (σ.cons (a.subst σ))) v T') :
      ∃ T, Interp Δ σ ρ (.sigma A B) T ∧
        HasType Δ ((Term.pair A B a b).subst σ) ((Term.sigma A B).subst σ)
          (sup (lefts w) (rights v)) T := by
    have h₁ := h.push hA hfst.symm hT hT hwT
    have hBB := hB.subst' hΔ h₁.stage
    have hY := (hwT.wf.lefts).sup hvT.wf.rights
    refine ⟨_, .sigma_accept (Same.refl hΔ hp) hT (hwT.move hΔ ⟨hfst, hfst.isType hΔ⟩)
      ((sB.eq h₁).1 hB') ?_ (.refl hΔ hY), .accept (.refl hΔ (.accept hp hY))⟩
    exact hvT.move hΔ ⟨.defeqDF hBB hsnd, _, hBB.symm⟩
  cases hl with
  | bot | join => cases hx
  | pair_left hx₀ ha₀ =>
    have ⟨w, T, hw, hxw, hT, hwT⟩ := sa.ty h hx₀
    have ⟨T', hT', hY⟩ := key hw hT hwT .bot .bot .bot
    refine ⟨_, T', (hw.pair_lefts hΔ).sup (.pair_rights hΔ .bot), ?_, hT', hY⟩
    exact (lefts_of_atomic ha₀ ▸ hxw.lefts).trans hΔ (.le_sup_left hΔ hw.wf.lefts .bot)
  | pair_right hx₀ ha₀
  have ⟨v, T₂, hv, hxv, hT₂, hvT⟩ := sb.ty h hx₀
  have ⟨w₁, hw₁, hB₁⟩ := (Interp.inst_iff hΔ h.wf).1 hT₂
  have ⟨w, T, hw, hw₁w, hT, hwT⟩ := sa.ty h hw₁
  rw [subst_inst, inst_lift_cons] at hvT
  have hρ := (Valuation.LE.push (fun i => .refl hΔ (h.wf i)) hw₁w :)
  have ⟨T', hT', hY⟩ := key hw hT hwT hv (hB₁.mono hΔ hρ) hvT
  refine ⟨_, T', (hw.pair_lefts hΔ).sup (hv.pair_rights hΔ), ?_, hT', hY⟩
  exact (rights_of_atomic ha₀ ▸ hxv.rights).trans hΔ (.le_sup_right hΔ hw.wf.lefts hv.wf.rights)

/-! ## Projections -/

theorem Interp.fst_of (ep : SoundEq Γ p p') (h : Adm Δ Γ σ σ' ρ)
    (hx : Interp Δ σ ρ (.fst p) x) : Interp Δ σ' ρ (.fst p') x := by
  generalize e : Term.fst p = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | fst hp => exact .fst ((ep h).1 hp)

theorem Interp.snd_of (ep : SoundEq Γ p p') (h : Adm Δ Γ σ σ' ρ)
    (hx : Interp Δ σ ρ (.snd p) x) : Interp Δ σ' ρ (.snd p') x := by
  generalize e : Term.snd p = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | snd hp => exact .snd ((ep h).1 hp)

theorem Sound.fstDF (sp : Sound Γ p p' (.sigma A B)) : Sound Γ (.fst p) (.fst p') A := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.fst_of sp.eq h), (·.fst_of sp.eq.symm h.symm)⟩,
    .of_atom fun h _ hx hl => ?_⟩
  cases hl with | bot | join => cases hx | fst hp
  have hΔ := h.ctx
  have ⟨_, w, _, T₀, _, hle, hY, s, hT₀, hw, _, hv⟩ := sp.ty.sigma_atom h hp trivial
  have hxw := (hle.atomic_sup (by trivial)).elim (·.left_lefts hw.wf) (·.left_rights.elim)
  have hfst := IsDefEq.fstDF₀ hΔ s.1
  refine ⟨w, T₀, .fst_lefts hΔ (hY.le hΔ ?_), hxw, hT₀, hw.move hΔ ⟨hfst, hfst.isType hΔ⟩⟩
  exact .le_sup_left hΔ hw.wf.lefts hv.wf.rights

theorem Sound.sndDF (hA : Γ ⊢ A : .sort u) (hB : A::Γ ⊢ B : .sort v)
    (sB : Sound (A::Γ) B B (.sort v)) (sp : Sound Γ p p' (.sigma A B)) :
    Sound Γ (.snd p) (.snd p') (B.inst (.fst p)) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.snd_of sp.eq h), (·.snd_of sp.eq.symm h.symm)⟩,
    .of_atom fun h _ hx hl => ?_⟩
  cases hl with | bot | join => cases hx | snd hp
  have hΔ := h.ctx
  have ⟨_, w, v, T₀, T', hle, hY, s, hT₀, hw, hT', hv⟩ := sp.ty.sigma_atom h hp trivial
  have hxv := (hle.atomic_sup (by trivial)).elim (·.right_lefts.elim) (·.right_rights hv.wf)
  have hfst := IsDefEq.fstDF₀ hΔ s.1
  have h₁ := h.push hA hfst.symm hT₀ hT₀ hw
  have hBB := hB.subst' hΔ h₁.stage
  have hsnd := inst_lift_cons ▸ IsDefEq.sndDF₀ hΔ s.1
  have hlw := LE.le_sup_left hΔ hw.wf.lefts hv.wf.rights
  have hrv := LE.le_sup_right hΔ hw.wf.lefts hv.wf.rights
  refine ⟨v, T', .snd_rights hΔ (hY.le hΔ hrv), hxv, ?_, ?_⟩
  · exact (Interp.inst_iff hΔ h.wf).2 ⟨w, .fst_lefts hΔ (hY.le hΔ hlw), (sB.eq h₁).1 hT'⟩
  · rw [Term.subst, subst_inst, inst_lift_cons]
    exact hv.move hΔ ⟨hsnd, _, hBB.symm⟩

/-! ## β and η for pairs -/

theorem Sound.pair_fst (sfst : Sound Γ (.fst (.pair A B a b)) (.fst (.pair A B a b)) A)
    (sa : Sound Γ a a A) : Sound Γ (.fst (.pair A B a b)) a A := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_),
    (·.of_atom h.ctx fun ha hx => .fst (.pair_left hx ha))⟩) sa.eq, sfst.ty⟩
  cases hx with | bot | join => cases ha | fst hp
  cases hp with | pair_left hx => exact hx

theorem Sound.pair_snd (ssnd : Sound Γ (.snd (.pair A B a b)) (.snd (.pair A B a b)) T)
    (sb : Sound Γ b b T) : Sound Γ (.snd (.pair A B a b)) b T := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_),
    (·.of_atom h.ctx fun ha hx => .snd (.pair_right hx ha))⟩) sb.eq, ssnd.ty⟩
  cases hx with | bot | join => cases ha | snd hp
  cases hp with | pair_right hx => exact hx

theorem Sound.fst_snd (sp : Sound Γ p p (.sigma A B))
    (spair : Sound Γ (.pair A B (.fst p) (.snd p)) (.pair A B (.fst p) (.snd p)) (.sigma A B)) :
    Sound Γ (.pair A B (.fst p) (.snd p)) p (.sigma A B) := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_),
    (·.of_atom h.ctx fun ha hx => ?_)⟩) sp.eq, spair.ty⟩
  · cases hx with
    | bot | join => cases ha
    | pair_left hx ha₀ => cases hx with | bot | join => cases ha₀ | fst hp => exact hp
    | pair_right hx ha₀ => cases hx with | bot | join => cases ha₀ | snd hp => exact hp
  have hΔ := h.ctx
  have ⟨_, w, v, _, _, hle, hY, _, _, hw, _, hv⟩ := sp.ty.sigma_atom h hx ha
  have hlw := LE.le_sup_left hΔ hw.wf.lefts hv.wf.rights
  have hrv := LE.le_sup_right hΔ hw.wf.lefts hv.wf.rights
  have := (Interp.pair_lefts (A := A) (B := B) (b := .snd p) hΔ (.fst_lefts hΔ (hY.le hΔ hlw))).sup
    (.pair_rights hΔ (.snd_rights hΔ (hY.le hΔ hrv)))
  exact this.le hΔ hle
