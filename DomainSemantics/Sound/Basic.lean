import DomainSemantics.Judgement

/-! # Soundness: structural rules and variables

The rules of `IsDefEq` that do not mention a former: symmetry, transitivity (both forms),
conversion, and variables. -/

namespace DomainSemantics

open Token

theorem Sound.symm (hΓ : ⊢ Γ) (hs : Γ ⊢ t ≡ t' : A) (h : Sound Γ t t' A) : Sound Γ t' t A :=
  ⟨h.eq.symm, h.ty.of_eq hΓ hs h.eq⟩

theorem Sound.trans (h₁ : Sound Γ t₁ t₂ A) (h₂ : Sound Γ t₂ t₃ A) : Sound Γ t₁ t₃ A :=
  ⟨h₁.eq.trans h₂.eq, h₁.ty⟩

/-- Semantic typing moves along agreement of definitionally equal types. -/
theorem SoundTy.of_tyEq (hAB : Γ ⊢ A ≡ B : .sort u) (he : SoundEq Γ A B) (ht : Γ ⊢ t : A)
    (h : SoundTy Γ t A) : SoundTy Γ t B := fun _ _ _ hA _ hx => by
  have ⟨y, T, hy, hxy, hT, hyT⟩ := h hA hx
  have hAB' := hAB.subst hA.ctx hA.stage
  refine ⟨y, T, hy, hxy, (he hA).1 hT, hyT.move hA.ctx ?_⟩
  exact ⟨.defeqDF hAB' (ht.subst hA.ctx hA.stage), _, hAB'.symm⟩

theorem Sound.defeqDF (hAB : Γ ⊢ A ≡ B : .sort u) (hAB' : Sound Γ A B (.sort u))
    (ht : Γ ⊢ t ≡ t' : A) (h : Sound Γ t t' A) : Sound Γ t t' B :=
  ⟨h.eq, h.ty.of_tyEq hAB hAB'.eq ht.hasType.1⟩

theorem Sound.bvar (hl : Lookup Γ i A) : Sound Γ (.bvar i) (.bvar i) A := by
  refine ⟨fun _ _ _ _ hA _ => ?_, fun _ _ _ hA _ hx => ?_⟩
  · exact (Interp.bvar_iff (hA.wf _)).trans (Interp.bvar_iff (hA.wf _)).symm
  · have ⟨T, hT, _, hRT⟩ := hA.lookup hl
    exact ⟨_, T, .bvar (.refl hA.ctx (hA.wf _)), hx.bvar_le (hA.wf _), hT, hRT⟩

/-- Semantic typing from realizers of the atomic observations. -/
theorem SoundTy.of_atom (H : ∀ {Δ σ ρ}, Adm Δ Γ σ σ ρ → ∀ {x}, x.Atomic → Interp Δ σ ρ t x →
      ∃ y T, Interp Δ σ ρ t y ∧ x.LE Δ y ∧ Interp Δ σ ρ A T ∧
        HasType Δ (t.subst σ) (A.subst σ) y T) :
    SoundTy Γ t A := fun _ _ _ hA x hx => by
  induction x with
  | bot => exact ⟨_, _, .bot, .bot .bot, .bot, .bot⟩
  | join x₁ x₂ ih₁ ih₂ =>
    have hj := hx.wf
    let .join h₁ h₂ e₁ e₂ := hj
    have ⟨y₁, T₁, hy₁, hxy₁, hT₁, hyT₁⟩ := ih₁ (hx.le hA.ctx (.inl (.refl hA.ctx h₁) hj))
    have ⟨y₂, T₂, hy₂, hxy₂, hT₂, hyT₂⟩ := ih₂ (hx.le hA.ctx (.inr (.refl hA.ctx h₂) hj))
    have hw₁ := hyT₁.wf; have hw₂ := hyT₂.wf
    have hT₁w := hT₁.wf; have hT₂w := hT₂.wf
    refine ⟨_, _, hy₁.sup hy₂, .join ?_ ?_ e₁ e₂, hT₁.sup hT₂, .sup ?_ ?_⟩
    · exact hxy₁.trans hA.ctx (.le_sup_left hA.ctx hw₁ hw₂)
    · exact hxy₂.trans hA.ctx (.le_sup_right hA.ctx hw₁ hw₂)
    · exact hyT₁.mono hA.ctx (.le_sup_left hA.ctx hT₁w hT₂w)
    · exact hyT₂.mono hA.ctx (.le_sup_right hA.ctx hT₁w hT₂w)
  | _ => exact H hA trivial hx

/-! ## Constants -/

/-- The constants: the formers without subterms. -/
def Term.IsConst : Term → Prop
  | .sort _ | .unit _ | .star _ | .nat | .zero => True
  | _ => False

namespace Interp

/-- The observations of a constant do not depend on the substitution or the valuation. -/
theorem restage (h : Interp Δ σ ρ e x) (he : e.IsConst) : Interp Δ σ' ρ' e x := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ he) (ih₂ he) hx hy
  | type s hy => exact .type s hy
  | prop s hy hn => exact .prop s hy hn
  | unit el => exact .unit el
  | nat el => exact .nat el
  | nat_zero s e => exact .nat_zero s e
  | nat_succ s _ hn e ih => exact .nat_succ s (ih trivial) hn e
  | zero el => exact .zero el
  | _ => cases he

theorem unit_noAccept (h : Interp Δ σ ρ (.unit r) x) : x.NoAccept := by
  generalize e : Term.unit r = t at h
  induction h with cases e
  | bot | unit => trivial
  | join _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ rfl, ih₂ rfl⟩

theorem star_eq_bot (h : Interp Δ σ ρ (.star r) x) : x = .bot := by
  generalize e : Term.star r = t at h
  induction h with cases e
  | bot => rfl
  | join _ _ hx _ ih₁ => cases hx (ih₁ rfl)

theorem zero_le (h : Interp Δ σ ρ .zero x) : x.LE Δ (.head .zero) := by
  generalize e : Term.zero = t at h
  induction h with cases e
  | bot => exact .bot (.head trivial)
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ rfl) (ih₂ rfl) hx hy
  | zero el => exact .head el

end Interp

theorem Sound.const (he : e.IsConst) (h : SoundTy Γ e A) : Sound Γ e e A :=
  ⟨fun _ _ _ _ _ _ => ⟨(·.restage he), (·.restage he)⟩, h⟩

/-- `Type` accepts every token, so each observation of a type code is its own realizer. -/
theorem SoundTy.type (ht : Γ ⊢ t : .type) : SoundTy Γ t .type := fun _ _ _ hA _ hx => by
  have ht' := ht.subst hA.ctx hA.stage
  refine ⟨_, _, hx, .refl hA.ctx hx.wf, .type (.refl hA.ctx ht') hx.wf, .accept ?_⟩
  exact .refl hA.ctx (.accept ht' hx.wf)

/-- `Prop` accepts the tokens with no acceptance, so each observation of a proposition code
with no acceptance is its own realizer. -/
theorem SoundTy.prop (ht : Γ ⊢ t : .prop)
    (hn : ∀ {Δ σ ρ}, Adm Δ Γ σ σ ρ → ∀ {x}, Interp Δ σ ρ t x → x.NoAccept) :
    SoundTy Γ t .prop := fun _ _ _ hA _ hx => by
  have ht' := ht.subst hA.ctx hA.stage
  refine ⟨_, _, hx, .refl hA.ctx hx.wf, .prop (.refl hA.ctx ht') hx.wf (hn hA hx), .accept ?_⟩
  exact .refl hA.ctx (.accept ht' hx.wf)

theorem Sound.sort : Sound Γ (.sort l) (.sort l) .type := .const trivial (.type .sort)

theorem Sound.nat : Sound Γ .nat .nat .type := .const trivial (.type .nat)

theorem Sound.unit : Sound Γ (.unit r) (.unit r) (.sort r) := by
  refine .const trivial ?_
  cases r
  · exact .prop .unit fun _ _ hx => hx.unit_noAccept
  · exact .type .unit

theorem Sound.star : Sound Γ (.star r) (.star r) (.unit r) := by
  refine .const trivial fun _ _ _ _ _ hx => ?_
  cases hx.star_eq_bot
  exact ⟨_, _, .bot, .bot .bot, .bot, .bot⟩

theorem Sound.zero : Sound Γ .zero .zero .nat := by
  refine .const trivial fun _ _ _ hA _ hx =>
    ⟨_, .accept .nat .zero (.head .zero), .zero (.refl trivial), hx.zero_le, ?_, ?_⟩
  · exact .nat_zero (.refl hA.ctx .zero) (.refl hA.ctx (.head trivial))
  · exact .accept (.refl hA.ctx (.accept .zero (.head trivial)))

/-! ## Propositions -/

/-- The contents accepted by an observation of `Prop` have no acceptance. -/
theorem Interp.prop_accept (h : Interp Δ σ ρ .prop T) (hl : LE Δ (.accept P t z) T) :
    z.NoAccept := by
  generalize e : Term.prop = A at h
  induction h with cases e
  | bot => cases hl.eq_bot
  | join _ _ _ _ ih₁ ih₂ => exact (hl.atomic_join (by trivial)).elim (ih₁ · rfl) (ih₂ · rfl)
  | prop _ _ hn => let .accept _ b₁ _ := hl; exact hn.anti b₁

theorem Token.HasType.noAccept (h : HasType Δ t A y T)
    (H : ∀ {P t z}, LE Δ (.accept P t z) T → z.NoAccept) : y.NoAccept := by
  induction h with
  | bot => trivial
  | accept h => exact H h
  | join _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ H, ih₂ H⟩
  | equiv _ _ h₂ ih => exact (ih H).anti h₂

/-- An observation of a semantic proposition has no acceptance (`observations.tex`,
Proposition 7.3(a)). -/
theorem SoundTy.noAccept (h : SoundTy Γ t .prop) (hA : Adm Δ Γ σ σ ρ) (hx : Interp Δ σ ρ t x) :
    x.NoAccept :=
  have ⟨_, _, _, hxy, hT, hyT⟩ := h hA hx
  .anti hxy (hyT.noAccept hT.prop_accept)

/-- An observation with no acceptance has no realizer other than `bot`. -/
theorem Token.HasType.eq_bot (h : HasType Δ t A v T) (hT : T.NoAccept) : v = .bot := by
  induction h with
  | bot => rfl
  | accept hl => cases hT.anti hl
  | join _ _ ex _ ih => cases ex (ih hT)
  | equiv _ _ h₂ ih => exact (ih hT ▸ h₂).eq_bot

/-- A semantic term of a type with no acceptance observes nothing. -/
theorem SoundTy.eq_bot (ht : SoundTy Γ t A) (hA : Adm Δ Γ σ σ ρ) (hx : Interp Δ σ ρ t x)
    (hn : ∀ {T}, Interp Δ σ ρ A T → T.NoAccept) : x = .bot :=
  have ⟨_, _, _, hxy, hT, hyT⟩ := ht hA hx
  (hyT.eq_bot (hn hT) ▸ hxy).eq_bot

theorem Sound.unit_eta (se : Sound Γ e e (.unit r))
    (sstar : Sound Γ (.star r) (.star r) (.unit r)) :
    Sound Γ (.star r) e (.unit r) := by
  refine ⟨.of_diag (fun h => ⟨fun hx => hx.star_eq_bot ▸ .bot, fun hx => ?_⟩) se.eq, sstar.ty⟩
  exact se.ty.eq_bot h hx (·.unit_noAccept) ▸ .bot
