import DomainSemantics.Sound.Basic
import DomainSemantics.Regular

/-! # Soundness: natural numbers -/

namespace DomainSemantics

open Token

theorem Interp.succ_lefts (hΔ : ⊢ Δ) (hn : Interp Δ σ ρ n w) :
    Interp Δ σ ρ (.succ n) (lefts w) := by
  induction w with
  | bot => exact .bot
  | join w₁ w₂ ih₁ ih₂ =>
    have hj := hn.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt lefts_eq_bot.1 e₁) (mt lefts_eq_bot.1 e₂)
    · exact hn.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact hn.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact .succ_left hn trivial

theorem Interp.succ_of (en : SoundEq Γ n n') (h : Adm Δ Γ σ σ' ρ)
    (hx : Interp Δ σ ρ (.succ n) x) : Interp Δ σ' ρ (.succ n') x := by
  generalize e : Term.succ n = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h rfl) (ih₂ h rfl) hx hy
  | succ el => exact .succ el
  | succ_left hx ha => exact .succ_left ((en h).1 hx) ha

theorem Sound.succDF (hn : Γ ⊢ n : .nat) (sn : Sound Γ n n' .nat) :
    Sound Γ (.succ n) (.succ n') .nat := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.succ_of sn.eq h), (·.succ_of sn.eq.symm h.symm)⟩,
    .of_atom fun {Δ σ ρ} h _ hx hl => ?_⟩
  have hΔ := h.ctx
  have hs := (IsDefEq.succDF hn).subst hΔ h.stage
  -- the realizer `succ ⊔ lefts w` from a realizer `w` of the predecessor
  have key {w T} (hT : Interp Δ σ ρ .nat T) (hwT : HasType Δ (n.subst σ) .nat w T) :
      ∃ T', Interp Δ σ ρ .nat T' ∧
        HasType Δ ((Term.succ n).subst σ) .nat (sup (.head .succ) (lefts w)) T' := by
    have hY : (sup (.head .succ) (lefts w)).WF Δ := .sup (.head trivial) hwT.wf.lefts
    exact ⟨_, .nat_succ (.refl hΔ hs) hT hwT (.refl hΔ hY), .accept (.refl hΔ (.accept hs hY))⟩
  cases hl with
  | bot | join => cases hx
  | succ el =>
    have ⟨T, hT, hY⟩ := key .bot .bot
    refine ⟨_, T, (Interp.succ (.refl trivial)).sup (.succ_lefts hΔ .bot), ?_, hT, hY⟩
    exact (LE.head el).trans hΔ (.le_sup_left hΔ (.head trivial) .bot)
  | succ_left hx₀ ha₀ =>
    have ⟨w, T, hw, hxw, hT, hwT⟩ := sn.ty h hx₀
    have ⟨T', hT', hY⟩ := key hT hwT
    refine ⟨_, T', (Interp.succ (.refl trivial)).sup (hw.succ_lefts hΔ), ?_, hT', hY⟩
    exact (lefts_of_atomic ha₀ ▸ hxw.lefts).trans hΔ (.le_sup_right hΔ (.head trivial) hw.wf.lefts)

/-! ## Case analysis -/

/-- A `natCase` computes at a stage where its scrutinee is `zero`. -/
theorem IsDefEq.natCase_zero_stage (hΔ : ⊢ Δ) (W : Ctx.SubstEq Δ σ σ Γ)
    (hC : .nat::Γ ⊢ C : .sort v) (ha : Γ ⊢ a : C.inst .zero)
    (hb : .nat::Γ ⊢ b : (C.lift' (.cons (.skip .refl))).inst (.succ (.bvar 0)))
    (hz : Δ ⊢ M.subst σ ≡ .zero : .nat) :
    Δ ⊢ (Term.natCase C M a b).subst σ ≡ a.subst σ : (C.inst M).subst σ := by
  have hΔN : ⊢ .nat::Δ := ⟨hΔ, _, .nat⟩
  have hC₁ := hC.subst hΔN (W.lift .nat .nat)
  have ha₁ := subst_inst ▸ ha.subst hΔ W
  have hb₁ := subst_succ_branch_swap C σ ▸ hb.subst hΔN (W.lift .nat .nat)
  rw [subst_inst]
  exact (hC₁.natCaseDF₀ hΔ hz ha₁ hb₁).trans <|
    (instDF hΔ .nat .sort hC₁ hz.symm).defeqDF (hC₁.natCase_zero₀ hΔ ha₁ hb₁)

/-- A `natCase` computes at a stage where its scrutinee is a successor. -/
theorem IsDefEq.natCase_succ_stage (hΔ : ⊢ Δ) (W : Ctx.SubstEq Δ σ σ Γ)
    (hC : .nat::Γ ⊢ C : .sort v) (ha : Γ ⊢ a : C.inst .zero)
    (hb : .nat::Γ ⊢ b : (C.lift' (.cons (.skip .refl))).inst (.succ (.bvar 0)))
    (hs : Δ ⊢ M.subst σ ≡ .succ n : .nat) :
    Δ ⊢ (Term.natCase C M a b).subst σ ≡ b.subst (σ.cons n) : (C.inst M).subst σ := by
  have hΔN : ⊢ .nat::Δ := ⟨hΔ, _, .nat⟩
  have hC₁ := hC.subst hΔN (W.lift .nat .nat)
  have ha₁ := subst_inst ▸ ha.subst hΔ W
  have hb₁ := subst_succ_branch_swap C σ ▸ hb.subst hΔN (W.lift .nat .nat)
  have h₂ := hC₁.natCase_succ₀ hΔ (hs.succ_regular (.inr rfl)) ha₁ hb₁
  rw [inst_lift_cons] at h₂
  rw [subst_inst]
  exact (hC₁.natCaseDF₀ hΔ hs ha₁ hb₁).trans ((instDF hΔ .nat .sort hC₁ hs.symm).defeqDF h₂)

/-- The motive at a scrutinee of the stage. -/
theorem IsDefEq.natCase_motive (hΔ : ⊢ Δ) (W : Ctx.SubstEq Δ σ σ Γ) (hC : .nat::Γ ⊢ C : .sort v)
    (he : Δ ⊢ M.subst σ ≡ N : .nat) : Δ ⊢ (C.inst M).subst σ ≡ (C.subst σ.lift).inst N : .sort v :=
  subst_inst ▸ instDF hΔ .nat .sort (hC.subst (Γ₀ := _ :: _) ⟨hΔ, _, .nat⟩ (W.lift .nat .nat)) he

theorem succ_branch_subst_cons {C : Term} {σ : Subst} :
    ((C.lift' (.cons (.skip .refl))).inst (.succ (.bvar 0))).subst (σ.cons n) =
    (C.subst σ.lift).inst (.succ n) := by
  rw [← inst_lift_cons, subst_succ_branch_swap, lift_cons_skip_inst_succ_inst]

theorem Subst.lift_l_cons_skip {σ : Subst} :
    ((σ.cons a).cons b).lift_l (.cons (.skip .refl)) = σ.cons b := by
  funext i; cases i <;> rfl

theorem Valuation.lift_l_push_skip {ρ : Valuation} :
    ((ρ.push w).push w').lift_l (.cons (.skip .refl)) = ρ.push w' := by
  funext i; cases i <;> rfl

/-- An observation of a successor is below the successor of an upper bound of the observations
of the predecessor. -/
theorem Interp.succ_le (hΔ : ⊢ Δ) (h : Interp Δ σ ρ (.succ n) x)
    (H : ∀ {y}, Interp Δ σ ρ n y → y.LE Δ w) (hw : w.WF Δ) :
    x.LE Δ (Token.sup (.head .succ) (lefts w)) := by
  have hY : (Token.sup (.head .succ) (lefts w)).WF Δ := .sup (.head trivial) hw.lefts
  generalize e : Term.succ n = t at h
  induction h with cases e
  | bot => exact .bot hY
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ H rfl) (ih₂ H rfl) hx hy
  | succ el => exact (LE.head el).trans hΔ (.le_sup_left hΔ (.head trivial) hw.lefts)
  | succ_left hx ha =>
    exact (lefts_of_atomic ha ▸ (H hx).lefts).trans hΔ (.le_sup_right hΔ (.head trivial) hw.lefts)

/-- One direction of the agreement of two case analyses. -/
theorem Interp.natCase_of (hM : Γ ⊢ M ≡ M' : .nat) (eM : SoundEq Γ M M') (ea : SoundEq Γ a a')
    (eb : SoundEq (.nat::Γ) b b') (h : Adm Δ Γ σ σ' ρ)
    (hx : Interp Δ σ ρ (.natCase C M a b) x) : Interp Δ σ' ρ (.natCase C' M' a' b') x := by
  have hMσ := hM.subst' h.ctx h.stage
  generalize e : Term.natCase C M a b = t at hx
  induction hx with cases e
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ h hMσ rfl) (ih₂ h hMσ rfl) hx hy
  | natCase_zero hz he ha => exact .natCase_zero ((eM h).1 hz) (hMσ.symm.trans he) ((ea h).1 ha)
  | natCase_succ hs hl he hT hn hb =>
    have hn' := he.succ_regular (.inr rfl)
    have h₁ := h.push .nat hn' hT (hT.restage trivial) hn
    exact .natCase_succ ((eM h).1 hs) ((eM h).1 hl) (hMσ.symm.trans he) (hT.restage trivial) hn
      ((eb h₁).1 hb)

theorem Sound.natCaseDF (hC : .nat::Γ ⊢ C : .sort v) (hM : Γ ⊢ M ≡ M' : .nat)
    (ha : Γ ⊢ a : C.inst .zero)
    (hb : .nat::Γ ⊢ b : (C.lift' (.cons (.skip .refl))).inst (.succ (.bvar 0)))
    (sC : Sound (.nat::Γ) C C' (.sort v)) (sM : Sound Γ M M' .nat)
    (sa : Sound Γ a a' (C.inst .zero))
    (sb : Sound (.nat::Γ) b b' ((C.lift' (.cons (.skip .refl))).inst (.succ (.bvar 0)))) :
    Sound Γ (.natCase C M a b) (.natCase C' M' a' b') (C.inst M) := by
  refine ⟨fun _ _ _ _ h _ => ⟨(·.natCase_of hM sM.eq sa.eq sb.eq h),
    (·.natCase_of hM.symm sM.eq.symm sa.eq.symm sb.eq.symm h.symm)⟩,
    .of_atom fun {Δ σ ρ} h _ hx hl => ?_⟩
  have hΔ := h.ctx
  have eC := sC.eq.trans sC.eq.symm
  have hρ {w w' : Token} (hw : w.LE Δ w') := (Valuation.LE.push (fun i => .refl hΔ (h.wf i)) hw :)
  cases hl with
  | bot | join => cases hx
  | natCase_zero hz he ha₀ =>
    have ⟨y, T, hy, hxy, hT, hyT⟩ := sa.ty h ha₀
    have ⟨w₀, hw₀, hC₀⟩ := (Interp.inst_iff hΔ h.wf).1 hT
    have hTz : Interp Δ σ ρ .nat (.accept .nat .zero (.head .zero)) :=
      .nat_zero (.refl hΔ .zero) (.refl hΔ (.head trivial))
    have h₁ := h.push .nat he.symm hTz hTz (.accept (.refl hΔ (.accept .zero (.head trivial))))
    have hCM := (Interp.inst_iff hΔ h.wf).2 ⟨_, hz, (eC h₁).1 (hC₀.mono hΔ (hρ hw₀.zero_le))⟩
    refine ⟨y, T, .natCase_zero hz he hy, hxy, hCM, (subst_inst ▸ hyT).move hΔ ?_⟩
    exact ⟨hC.natCase_zero_stage hΔ h.stage ha hb he, _, hC.natCase_motive hΔ h.stage he⟩
  | natCase_succ hs hl he hT hn hb₀ =>
    have hn' := he.succ_regular (.inr rfl)
    have h₁ := h.push .nat hn' hT hT hn
    have ⟨y, T', hy, hxy, hT', hyT⟩ := sb.ty h₁ hb₀
    have ⟨w₁, hw₁, hC₁⟩ := (Interp.inst_iff hΔ h₁.wf).1 hT'
    have hC₂ := Subst.lift_l_cons_skip ▸ Valuation.lift_l_push_skip ▸ Interp.lift'_iff.1 hC₁
    have hle := hw₁.succ_le hΔ (·.bvar_le hn.wf) hn.wf
    have hY : (sup (.head .succ) (lefts _)).WF Δ := .sup (.head trivial) hn.wf.lefts
    have hTs := Interp.nat_succ (Same.refl hΔ (.succDF hn')) hT hn (.refl hΔ hY)
    have h₂ := h.push .nat he.symm hTs hTs (.accept (.refl hΔ (.accept (.succDF hn') hY)))
    have hCM := (Interp.inst_iff hΔ h.wf).2 ⟨_, hs.sup hl, (eC h₂).1 (hC₂.mono hΔ (hρ hle))⟩
    refine ⟨y, T', .natCase_succ hs hl he hT hn hy, hxy, hCM, ?_⟩
    refine (succ_branch_subst_cons ▸ hyT).move hΔ ?_
    exact ⟨hC.natCase_succ_stage hΔ h.stage ha hb he, _, hC.natCase_motive hΔ h.stage he⟩

theorem Interp.succ_lefts_inv (hΔ : ⊢ Δ) (h : Interp Δ σ ρ (.succ n) (lefts w)) :
    Interp Δ σ ρ n w := by
  induction w with
  | bot => exact .bot
  | join w₁ w₂ ih₁ ih₂ =>
    have hj := h.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) (mt (lefts_eq_bot.2 ·) e₁) (mt (lefts_eq_bot.2 ·) e₂)
    · exact h.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact h.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => let .succ_left h _ := h; exact h

/-! ## ι-rules -/

theorem Sound.natCase_zero (snc : Sound Γ (.natCase C .zero a b) (.natCase C .zero a b) T)
    (sa : Sound Γ a a T) : Sound Γ (.natCase C .zero a b) a T := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_),
    (.natCase_zero (.zero (.refl trivial)) .zero ·)⟩) sa.eq, snc.ty⟩
  cases hx with
  | bot | join => cases ha
  | natCase_zero _ _ hx => exact hx
  | natCase_succ hs => let .zero e := hs; cases e

theorem Sound.natCase_succ (hn : Γ ⊢ n : .nat) (sn : Sound Γ n n .nat)
    (sb : Sound (.nat::Γ) b b B)
    (snc : Sound Γ (.natCase C (.succ n) a b) (.natCase C (.succ n) a b) T)
    (sinst : Sound Γ (b.inst n) (b.inst n) T) :
    Sound Γ (.natCase C (.succ n) a b) (b.inst n) T := by
  refine ⟨.of_diag (fun h => ⟨(·.of_atom h.ctx fun ha hx => ?_), fun hx => ?_⟩) sinst.eq, snc.ty⟩
  · cases hx with
    | bot | join => cases ha
    | natCase_zero hz => let .succ e := hz; cases e
    | natCase_succ _ hl he hT hn₀ hb
    have h₁ := h.push .nat (he.succ_inj h.ctx).symm hT hT hn₀
    exact (Interp.inst_iff h.ctx h.wf).2 ⟨_, hl.succ_lefts_inv h.ctx, (sb.eq h₁).1 hb⟩
  have ⟨w, hw, hb⟩ := (Interp.inst_iff h.ctx h.wf).1 hx
  have ⟨w', T, hw', hww, hT, hwT⟩ := sn.ty h hw
  have hρ := (Valuation.LE.push (fun i => .refl h.ctx (h.wf i)) hww :)
  refine .natCase_succ (.succ (.refl trivial)) (hw'.succ_lefts h.ctx) ?_ hT hwT (hb.mono h.ctx hρ)
  exact .succDF (hn.subst h.ctx h.stage)
