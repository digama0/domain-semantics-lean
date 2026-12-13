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

/-! ## λ -/

/-- One direction of the agreement of two λs. -/
theorem Interp.lam_of (hA : Γ ⊢ A ≡ A' : .sort u) (eA : SoundEq Γ A A')
    (eb : SoundEq (A::Γ) b b') (h : Adm Δ Γ σ σ' ρ) (hx : Interp Δ σ ρ (.lam A b) x) :
    Interp Δ σ' ρ (.lam A' b') x := by
  generalize e : Term.lam A b = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | lam s hT hw hle hb hy
  have hA₁ := hA.subst' h.ctx h.stage
  let ⟨hD, _, hDA⟩ := s
  have hu := IsDefEq.defeqDF hDA hD.hasType.2
  have h' := h.push hA.hasType.1 hu hT ((eA h.right).2 ((eA h).1 hT)) hw
  refine .lam (s.trans ⟨hu, _, hA₁⟩) ((eA h).1 hT) ?_ hle ((eb h').1 hb) hy
  exact hw.move h.ctx ⟨.defeqDF hA₁ hu, _, hA₁.symm⟩

/-- The rows of `λ` at an argument, for an observation of the body. -/
theorem Interp.lam_rows (hΔ : ⊢ Δ) (s : Same Δ D u' (A.subst σ) u) (hT : Interp Δ σ ρ A T)
    (hw : HasType Δ u (A.subst σ) w T) (hle : w.LE Δ w')
    (hb : Interp Δ (σ.cons u) (ρ.push w) b z) : Interp Δ σ ρ (.lam A b) (rows D u' w' z) := by
  induction z with
  | bot => exact .bot
  | join z₁ z₂ ih₁ ih₂ =>
    have hj := hb.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt rows_eq_bot.1 e₁) (mt rows_eq_bot.1 e₂)
    · exact hb.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact hb.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .lam s hT hw hle hb trivial

theorem Sound.lamDF (hΓ : ⊢ Γ) (hA : Γ ⊢ A ≡ A' : .sort u) (hb : A::Γ ⊢ b ≡ b' : B)
    (sA : Sound Γ A A' (.sort u)) (sb : Sound (A::Γ) b b' B) (sb' : Sound (A'::Γ) b b' B) :
    Sound Γ (.lam A b) (.lam A' b') (.forallE A B) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.lam_of hA sA.eq sb.eq h), ?_⟩, .of_atom fun h _ hx hl => ?_⟩
  · exact (·.lam_of hA.symm sA.eq.symm sb'.eq.symm h.symm)
  cases hl with
  | bot | join => cases hx
  | lam s hT hw hle hbody hy
  have hΔ := h.ctx
  have hAσ := hA.hasType.1.subst hΔ h.stage
  let ⟨hD, _, hDA⟩ := s
  have hu := IsDefEq.defeqDF hDA hD.hasType.2
  have ⟨z, T', hz, hyz, hT', hzT⟩ := sb.ty (h.push hA.hasType.1 hu hT hT hw) hbody
  have hne : z ≠ .bot := fun e => hy.ne_bot (e ▸ hyz).eq_bot
  have hlam := (IsDefEq.lamDF₀ hΓ hA hb).hasType.1.subst hΔ h.stage
  have hbσ := hb.hasType.1.subst (Γ₀ := _ :: _) ⟨hΔ, _, hAσ⟩ (h.stage.lift hA.hasType.1 hAσ)
  have hβ := IsDefEq.beta₀ hΔ hbσ hu
  simp only [inst_lift_cons] at hβ
  have hr := WF.rows hu hw.wf hz.wf
  have hT₁ := Interp.forallE_accept (Same.refl hΔ hlam) hT hw hT'
    (hzT.move hΔ ⟨hβ, hβ.isType hΔ⟩) hne (Equiv.refl hΔ hr)
  refine ⟨_, _, .lam_rows hΔ (Same.refl hΔ hu) hT hw (.refl hΔ hw.wf) hz, ?_, hT₁, ?_⟩
  · exact rows_of_atomic hy ▸ LE.rows s hle hyz
  · exact .accept (.refl hΔ (.accept hlam hr))

/-! ## Application -/

/-- An acceptance in an observation of a Π-type is a batch of rows as in `forallE_accept`. -/
theorem Interp.forallE_accept_inv (hΔ : ⊢ Δ) (hT : Interp Δ σ ρ (.forallE A B) T)
    (hl : LE Δ (.accept P t x) T) :
    ∃ f u w v T₀ T', Same Δ P t (.subst (.forallE A B) σ) f ∧
      Equiv Δ x (rows (A.subst σ) u w v) ∧ Interp Δ σ ρ A T₀ ∧
      HasType Δ u (A.subst σ) w T₀ ∧ Interp Δ (σ.cons u) (ρ.push w) B T' ∧
      HasType Δ (.app f u) (B.subst (σ.cons u)) v T' ∧ v ≠ .bot := by
  generalize e : Term.forallE A B = A₀ at hT
  induction hT with cases e
  | bot => cases hl.eq_bot
  | join _ _ _ _ ih₁ ih₂ => exact (hl.atomic_join (by trivial)).elim (ih₁ · rfl) (ih₂ · rfl)
  | forallE => cases hl
  | forallE_accept s hT₀ hw hT' hv hne e
  let .accept s' b₁ b₂ := hl
  exact ⟨_, _, _, _, _, _, s'.trans s, Equiv.trans hΔ ⟨b₁, b₂⟩ e, hT₀, hw, hT', hv, hne⟩

/-- The outputs of a batch of rows of `f` at the argument `a`, read at an observation of `a`, are
observations of the application. -/
theorem Interp.app_rows (hΔ : ⊢ Δ) (hf : Interp Δ σ ρ f (rows D (a.subst σ) w v))
    (ha : Interp Δ σ ρ a w) : Interp Δ σ ρ (.app f a) v := by
  induction v with
  | bot => exact .bot
  | join v₁ v₂ ih₁ ih₂ =>
    have hj := hf.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt (rows_eq_bot.2 ·) e₁) (mt (rows_eq_bot.2 ·) e₂)
    · exact hf.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact hf.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .app hf ha

/-- A row of a semantically typed function lies below an accepted batch of rows. -/
theorem SoundTy.row (tf : SoundTy Γ f (.forallE A B)) (h : Adm Δ Γ σ σ ρ)
    (hr : Interp Δ σ ρ f (.row D t w y)) :
    ∃ g u w₀ v T₀ T', Same Δ D t (A.subst σ) u ∧ LE Δ w₀ w ∧ LE Δ y v ∧
      Interp Δ σ ρ f (rows (A.subst σ) u w₀ v) ∧
      Same Δ (.subst (.forallE A B) σ) (f.subst σ) (.subst (.forallE A B) σ) g ∧
      Interp Δ σ ρ A T₀ ∧ HasType Δ u (A.subst σ) w₀ T₀ ∧
      Interp Δ (σ.cons u) (ρ.push w₀) B T' ∧
      HasType Δ (.app g u) (B.subst (σ.cons u)) v T' ∧ v ≠ .bot := by
  have ⟨Y, T, hY, hrY, hT, hYT⟩ := tf h hr
  have ⟨x, hl, hrx, hxY⟩ := hYT.atom h.ctx (by trivial) hrY
  have ⟨g, u, w₀, v, T₀, T', s, ex, hT₀, hw₀, hT', hv, hne⟩ := hT.forallE_accept_inv h.ctx hl
  have ⟨sD, hw, hy⟩ := (hrx.trans h.ctx ex.1).row_rows
  refine ⟨g, u, w₀, v, T₀, T', sD, hw, hy, ?_, s, hT₀, hw₀, hT', hv, hne⟩
  exact hY.le h.ctx (ex.2.trans h.ctx hxY)

/-- One direction of the agreement of two applications. -/
theorem Interp.app_of (ha : Γ ⊢ a ≡ a' : A) (ef : SoundEq Γ f f')
    (tf : SoundTy Γ f (.forallE A B)) (ea : SoundEq Γ a a')
    (h : Adm Δ Γ σ σ' ρ) (hx : Interp Δ σ ρ (.app f a) x) : Interp Δ σ' ρ (.app f' a') x := by
  generalize e : Term.app f a = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | app hr hw
  have ⟨_, _, _, _, _, _, ⟨_, _, hDA⟩, _⟩ := tf.row h.left hr
  let .row _ hw' hy hya := hr.wf
  have haa := ha.subst' h.ctx h.stage
  have s : Same Δ _ _ _ _ := ⟨.defeqDF hDA.symm haa.symm, _, hDA.hasType.1⟩
  exact .app (((ef h).1 hr).le h.ctx (.row s (.refl h.ctx hw') (.refl h.ctx hy) hya hya))
    ((ea h).1 hw)

theorem Sound.appDF (hΓ : ⊢ Γ) (hA : Γ ⊢ A : .sort u) (hB : A::Γ ⊢ B : .sort v)
    (hf : Γ ⊢ f ≡ f' : .forallE A B) (ha : Γ ⊢ a ≡ a' : A) (sB : Sound (A::Γ) B B (.sort v))
    (sf : Sound Γ f f' (.forallE A B)) (sa : Sound Γ a a' A) :
    Sound Γ (.app f a) (.app f' a') (B.inst a) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.app_of ha sf.eq sf.ty sa.eq h), ?_⟩,
    .of_atom fun h _ hx hl => ?_⟩
  · exact (·.app_of ha.symm sf.eq.symm (sf.ty.of_eq hΓ hf sf.eq) sa.eq.symm h.symm)
  cases hl with | bot | join => cases hx | app hr hw
  have hΔ := h.ctx
  have ⟨_, _, w₀, v, T₀, T', ⟨hD, _, hDA⟩, hw₀w, hyv, hrows, s, hT₀, hw₀, hT', hv, _⟩ :=
    sf.ty.row h hr
  have hau := (IsDefEq.defeqDF hDA hD).symm
  have h₁ := h.push hA hau hT₀ hT₀ hw₀
  have hBB := hB.subst' hΔ h₁.stage
  have happ := IsDefEq.appDF₀ hΔ s.1 hau.symm
  rw [inst_lift_cons] at happ
  have hrows' := LE.rows ⟨hau.symm, hau.isType hΔ⟩ (.refl hΔ hw₀.wf) (.refl hΔ hv.wf)
  refine ⟨v, T', .app_rows hΔ (hrows.le hΔ hrows') (hw.le hΔ hw₀w), hyv, ?_, ?_⟩
  · exact (Interp.inst_iff hΔ h.wf).2 ⟨w₀, hw.le hΔ hw₀w, (sB.eq h₁).1 hT'⟩
  · rw [Term.subst, subst_inst, inst_lift_cons]
    exact hv.move hΔ ⟨happ, _, hBB.symm⟩

/-- An atomic observation of a semantically typed function is a row. -/
theorem SoundTy.atom_row (tf : SoundTy Γ f (.forallE A B)) (h : Adm Δ Γ σ σ ρ)
    (hx : Interp Δ σ ρ f x) (ha : x.Atomic) : ∃ D t w y, x = .row D t w y :=
  have ⟨_, _, _, hxY, hT, hYT⟩ := tf h hx
  have ⟨_, hl, hxv, _⟩ := hYT.atom h.ctx ha hxY
  have ⟨_, _, _, _, _, _, _, ex, _⟩ := hT.forallE_accept_inv h.ctx hl
  (hxv.trans h.ctx ex.1).row_of_rows ha

/-! ## β and η -/

theorem Sound.beta (hA : Γ ⊢ A : .sort u) (he' : Γ ⊢ e' : A) (se : Sound (A::Γ) e e B)
    (se' : Sound Γ e' e' A) (sapp : Sound Γ (.app (.lam A e) e') (.app (.lam A e) e') (B.inst e'))
    (sinst : Sound Γ (e.inst e') (e.inst e') (B.inst e')) :
    Sound Γ (.app (.lam A e) e') (e.inst e') (B.inst e') := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_), fun hx => ?_⟩) sinst.eq, sapp.ty⟩
  · cases hx with | bot | join => cases ha | app hr hw
    cases hr with | lam s hT hw₁ hle hb
    let ⟨hD, _, hDA⟩ := s
    have h₁ := h.push hA (IsDefEq.defeqDF hDA hD).symm hT hT hw₁
    exact (Interp.inst_iff h.ctx h.wf).2 ⟨_, hw.le h.ctx hle, (se.eq h₁).1 hb⟩
  have ⟨w, hw, hb⟩ := (Interp.inst_iff h.ctx h.wf).1 hx
  have ⟨w₂, T, hw₂, hww, hT, hwT⟩ := se'.ty h hw
  have hρ := (Valuation.LE.push (fun i => .refl h.ctx (h.wf i)) hww :)
  refine .app_rows h.ctx (.lam_rows h.ctx (Same.refl h.ctx ?_) hT hwT (.refl h.ctx hwT.wf)
    (hb.mono h.ctx hρ)) hw₂
  exact he'.subst h.ctx h.stage

theorem Sound.eta (se : Sound Γ e e (.forallE A B))
    (sl : Sound Γ (.lam A (.app e.lift (.bvar 0))) (.lam A (.app e.lift (.bvar 0)))
      (.forallE A B)) :
    Sound Γ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B) := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_),
    (·.of_atom h.ctx fun ha hx => ?_)⟩) se.eq, sl.ty⟩
  · let .lam ⟨hD, _, hDA⟩ hT hw hle (.app hr hv) hy := hx
    have hr := Interp.lift'_iff.1 hr
    have ⟨_, _, _, _, _, _, ⟨_, _, hD₂A⟩, _⟩ := se.ty.row h hr
    let .row _ _ hyw _ := hr.wf
    refine hr.le h.ctx (.row ⟨hD, _, hDA.trans' hD₂A.symm⟩ ?_ (.refl h.ctx hyw) hy hy)
    exact (hv.bvar_le hw.wf).trans h.ctx hle
  obtain ⟨D, t, w, y, rfl⟩ := se.ty.atom_row h hx ha
  have ⟨_, u, w₀, v, T₀, _, ⟨hD, _, hDA⟩, hw₀w, hyv, hrows, _, hT₀, hw₀, _⟩ := se.ty.row h hx
  let .row _ _ _ hya := hx.wf
  have hu := (IsDefEq.defeqDF hDA hD).hasType.2
  have hw₀' := hw₀.wf
  have hr := hrows.le h.ctx <| rows_of_atomic hya ▸ LE.rows (.refl h.ctx hu) (.refl h.ctx hw₀') hyv
  exact .lam ⟨hD, _, hDA⟩ hT₀ hw₀ hw₀w (.app (Interp.lift'_iff.2 hr) (.bvar (.refl h.ctx hw₀'))) hya
