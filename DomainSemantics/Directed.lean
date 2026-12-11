import DomainSemantics.Interp

/-! # Directedness and stage invariance

Two approximants of a well-typed term, at two definitionally equal
substitutions, have a common upper bound that is an approximant at both
(`SoundDir`).  At one substitution this is directedness, intgrah's
`HasIdeality`, which lets the approximant set be read as an ideal; with
`⊥` as one of the two it is stage invariance (`IsDefEq.stage`), which his
quotient gives for free.

It is an induction on typing, before soundness and independent of it.
Each rule's case is a directedness lemma (`DirAt`, at one substitution)
and a stage lemma (`StageInv`), combined by `SoundDir.mk`; a binder's
directedness reads its body's whole bundle, through `graph_cross`.

Because it stands alone, the bundle holds of every well-typed term
before anything downstream runs, so nothing downstream carries a
directedness premise.  A lemma that needs two approximants joined takes a
*typing* and reads `IsDefEq.dir`; a substitution's in-range slots go
through `Ctx.SubstEq.dir`, and nothing asks about the others. -/

namespace DomainSemantics

/-- Directedness of the approximant set at one substitution: his
`HasIdeality`.

**Not** a conclusion of `IsDefEq.sound`, and not a lemma about `Interp`
alone either: it is part of `IsDefEq.dir`, its own induction on *typing*.
Two things decide that.

It cannot be about raw terms, because joining two λ-shapes appends their
graphs and the `lam` rule demands the result well formed, whose coherence
conjunct includes the cross pairs: entries of the two graphs whose labels
are definitionally equal must have compatible outputs.  Discharging that
relates the two bodies' substitutions by the label equation, and that is
a *typed* substitution equality, so the binder's annotation has to be
typed, which a raw term does not say.  That is the whole residue of intgrah's quotient,
where a stage is a morphism and carries its typing.

But it need not travel with `SoundEq`/`SoundTy` either, and it should not:
the hypothesis here is `Valuation.WF`, not `Adm`, so the recursive call
under a binder — at the joined argument slot — has nothing to type.  With
`Adm` it would need the joined slot named at an approximant of `⟦A⟧`,
which is a join-closure obligation this induction is better off not
having: under `Valuation.WF` there is no slot typing to maintain at all.  His `IsIdealValued` is likewise
directedness at *every* shape, and `popl27`'s `compat_join` takes no `Fits`.
His bundling into `RawTermProperties` is forced only because his
application is a sup over `sourceQuery` and needs `PiReady` plus
fixedness to collapse; ours names the label and looks up once.

The conclusion is his `IsDirected` — a common upper bound *in the set* —
rather than `popl27`'s `Compat ∧ join`, which is `DirAt.join`. -/
def DirAt (Γ : List Term) (t : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ ρ}, ⊢ Δ → Ctx.SubstEq Δ σ σ Γ → Valuation.WF Δ Γ ρ →
    ∀ {{m₁ m₂}}, Interp Δ Γ t σ ρ m₁ → Interp Δ Γ t σ ρ m₂ →
      ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s

/-- Stage invariance: an approximant at one substitution is one at any
definitionally equal substitution, at a well-formed valuation. -/
def StageInv (Γ : List Term) (t : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ σ₂ ρ}, ⊢ Δ → Ctx.SubstEq Δ σ σ₂ Γ → Valuation.WF Δ Γ ρ →
    ∀ {{m}}, Interp Δ Γ t σ ρ m → Interp Δ Γ t σ₂ ρ m

/-- **The bundle**: directedness across two definitionally equal
substitutions.  Two approximants, one at each, have a common upper bound
that is an approximant at both.  At `σ₂ = σ` this is `DirAt`; with `⊥` as
the second approximant it is `StageInv`; and the two together give it back
(`SoundDir.mk`). -/
def SoundDir (Γ : List Term) (t : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ σ₂ ρ}, ⊢ Δ → Ctx.SubstEq Δ σ σ₂ Γ → Valuation.WF Δ Γ ρ →
    ∀ {{m₁ m₂}}, Interp Δ Γ t σ ρ m₁ → Interp Δ Γ t σ₂ ρ m₂ →
      ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ Interp Δ Γ t σ₂ ρ s ∧
        TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s

theorem SoundDir.diag {Γ : List Term} {t} (h : SoundDir Γ t) : DirAt Γ t :=
  fun _ _ _ hΔ W hwρ _ _ h₁ h₂ =>
    have ⟨s, hws, hs, _, hl₁, hl₂⟩ := h hΔ W hwρ h₁ h₂
    ⟨s, hws, hs, hl₁, hl₂⟩

theorem SoundDir.stage {Γ : List Term} {t} (h : SoundDir Γ t) : StageInv Γ t :=
  fun _ _ _ _ hΔ W hwρ _ hm =>
    have ⟨_, _, _, hs, hl, _⟩ := h hΔ W hwρ hm (Interp.bot (n := 0))
    hs.mono hΔ hl

theorem SoundDir.mk {Γ : List Term} {t} (hd : DirAt Γ t) (hs : StageInv Γ t) :
    SoundDir Γ t := by
  intro Δ σ σ₂ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  have ⟨s, hws, hs', hl₁, hl₂⟩ := hd hΔ W.left hwρ h₁ (hs hΔ (W.symm hΔ) hwρ h₂)
  exact ⟨s, hws, hs', hs hΔ W hwρ hs', hl₁, hl₂⟩

/-- Directedness gives compatibility and the join, `popl27`'s form. -/
theorem DirAt.join {Γ : List Term} {t} (h : DirAt Γ t) {Δ σ ρ} (hΔ : ⊢ Δ)
    (W : Ctx.SubstEq Δ σ σ Γ) (hρ : ρ.WF Δ Γ) {m₁ m₂}
    (h₁ : Interp Δ Γ t σ ρ m₁) (h₂ : Interp Δ Γ t σ ρ m₂) :
    TShape.Compat Δ m₁ m₂ ∧ Interp Δ Γ t σ ρ (m₁.join m₂) :=
  have ⟨_, hws, hs, hle₁, hle₂⟩ := h hΔ W hρ h₁ h₂
  ⟨.of_common_upper hΔ hws hle₁ hle₂, hs.mono hΔ (TShape.join_le hΔ hle₁ hle₂)⟩

theorem SoundDir.join {Γ : List Term} {t} (h : SoundDir Γ t) {Δ σ ρ} (hΔ : ⊢ Δ)
    (W : Ctx.SubstEq Δ σ σ Γ) (hρ : ρ.WF Δ Γ) {m₁ m₂}
    (h₁ : Interp Δ Γ t σ ρ m₁) (h₂ : Interp Δ Γ t σ ρ m₂) :
    TShape.Compat Δ m₁ m₂ ∧ Interp Δ Γ t σ ρ (m₁.join m₂) :=
  h.diag.join hΔ W hρ h₁ h₂

/-- Directedness for such a term: `⊥` is its own upper bound. -/
theorem dir_of_bot {Γ : List Term} {t : Term}
    (h : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.2 = .bot) : DirAt Γ t :=
  fun _ _ _ _ _ _ _ _ hm₁ hm₂ =>
  ⟨.bot, trivial, .of_bot rfl, TShape.bot_le' (h hm₁), TShape.bot_le' (h hm₂)⟩

/-- Directedness for a variable: its slot bounds everything. -/
theorem dir_bvar {Γ : List Term} {i : Nat} {A : Term} (hlk : Lookup Γ i A) :
    DirAt Γ (.bvar i) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  refine ⟨ρ i, hwρ hlk, .bvar hlk (.refl (hwρ hlk)), ?_, ?_⟩
  · cases h₁ with | bot => exact TShape.bot_le' rfl | bvar _ hle => exact hle
  · cases h₂ with | bot => exact TShape.bot_le' rfl | bvar _ hle => exact hle

/-- Directedness for such a term: the canonical shape bounds everything. -/
theorem dir_atom {Γ : List Term} {t : Term} {s : TShape}
    (hle : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.LE Δ s)
    (hmk : ∀ {Δ Γ' σ ρ m}, m.LE Δ s → Interp Δ Γ' t σ ρ m)
    (hws : ∀ {Δ : List Term}, s.WF Δ) : DirAt Γ t :=
  fun _ _ _ _ _ _ _ _ hm₁ hm₂ =>
  ⟨s, hws, hmk (.refl hws), hle hm₁, hle hm₂⟩

/-! ## Directedness

Directedness is always established through a **common upper bound**: that
is the whole content of `DirAt`, and compatibility and the join come
off it by `DirAt.join`.  `Compat` has no introduction rule of its
own, so there is no other way.

The Π case is intgrah's `BasisAction.pi_isDirected` — bound the two
domain shapes inside `⟦A⟧`, append the two graphs, and the generator is
monotone in both — resting on his `GraphValid.internallyCompatible` for
the appended graph's cross pairs.  That argument transfers step for step,
with the body's bundle doing the work his quotient does for free:

| his | ours |
|---|---|
| the label equation puts both memberships in one lower set | the body's `SoundDir` across the two labels |
| `Compatible.upper` | the join of the two inputs |
| monotonicity of the codomain family in its argument | `Interp.mono_val` |
| `IsIdealValued` at that upper bound | the same `SoundDir` |
| `Compatible.of_common_upper` | ours, same name |

His `IsIdealValued` is directedness at *every* argument shape, with no
"the argument is in `⟦A⟧`" side condition, because his body action coerces
its argument through `rawExtend ⟦A⟧` first.  Ours is `DirAt` under a
`Valuation.WF` hypothesis, which asks nothing of the slot either — and
that is what keeps join-closure of a type's extension out of this
proof. -/

/-! ## Stage invariance, former by former

Each former's case of the old `Interp.stage`, now a closure lemma: the
subterms' stage invariance (from their bundles) gives the former's.  The
typing of the term is only inverted for its annotations' typings, which
move its labels. -/

theorem stage_of_bot {Γ : List Term} {t : Term}
    (h : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.2 = .bot) : StageInv Γ t :=
  fun _ _ _ _ _ _ _ _ hm => .of_bot (h hm)

theorem stage_bvar {Γ : List Term} {i : Nat} : StageInv Γ (.bvar i) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | bvar hlk hle => exact .bvar hlk hle

theorem stage_sort {Γ : List Term} {u} : StageInv Γ (.sort u) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | sort hle => exact .sort hle

theorem stage_unit {Γ : List Term} {r} : StageInv Γ (.unit r) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | unit hle => exact .unit hle

theorem stage_nat {Γ : List Term} : StageInv Γ .nat := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | nat hle => exact .nat hle

theorem stage_zero {Γ : List Term} : StageInv Γ .zero := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | zero hle => exact .zero hle

theorem stage_refl {Γ : List Term} {r a} : StageInv Γ (.refl r a) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | refl hle => exact .refl hle

theorem stage_succ {Γ : List Term} {N : Term} (ih : StageInv Γ N) : StageInv Γ (.succ N) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | succ hv hle
  exact .succ (ih hΔ W hwρ hv) hle

theorem stage_fst {Γ : List Term} {p : Term} (ih : StageInv Γ p) : StageInv Γ (.fst p) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | fst hp hle
  exact .fst (ih hΔ W hwρ hp) hle

/-- The query moves by the clause's `Stable` premise. -/
theorem stage_snd {Γ : List Term} {p : Term} (ih : StageInv Γ p) : StageInv Γ (.snd p) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | snd hp hlab hle hty
  have heq := hty.move hΔ W
  exact .snd (ih hΔ W hwρ hp) (hlab.trans heq) hle (hty.stage W)

/-- The query moves by the clause's `Stable` premise: the one case whose
label equation no typing in `Γ` supplies. -/
theorem stage_app {Γ : List Term} {F a : Term} (ihF : StageInv Γ F) (iha : StageInv Γ a) :
    StageInv Γ (.app F a) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | app hF hx hev hle hty
  have heq := hty.move hΔ W
  refine .app (ihF hΔ W hwρ hF) (iha hΔ W hwρ hx) ?_ hle (hty.stage W)
  exact hev.mono hΔ ⟨heq.hasType.1.isType hΔ, heq⟩ (.refl hx.wf)

theorem stage_lam {Γ : List Term} {A b T : Term} (hAnn : Γ ⊢ .lam A b : T)
    (ihA : StageInv Γ A) (ihb : StageInv (A :: Γ) b) : StageInv Γ (.lam A b) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨⟨u, hA⟩, _⟩ := hAnn.lam_regular (.inl rfl)
  have hAσ : TyEq Δ (A.subst σ) (A.subst σ₂) := ⟨u, hA.subst' hΔ W⟩
  cases H with | bot => exact .bot | @lam _ _ _ _ _ _ _ _ _ hAint hdty hwf hNV hbody hle _
  refine .lam (ihA hΔ W hwρ hAint) hdty ⟨hwf.1, hwf.2.1, hwf.2.2.1.retype hAσ, hAσ.refl_r⟩ hNV
    (fun e he => ?_) ?_ ⟨u, hA⟩
  · have hwe := hwf.2.2.1.1 e he
    have W' : Ctx.SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
    exact ihb hΔ W' (hwρ.push (u := e.inp.T) hwe.2.2.1) (hbody e he)
  exact hle.trans hΔ (TShape.LE.T.2 ⟨.refl hwf.2.2.1, hwf.1, hwf.2.1, hAσ, hwf.2.2.2⟩)

theorem stage_forallE {Γ : List Term} {A B T : Term} (hAnn : Γ ⊢ .forallE A B : T)
    (ihA : StageInv Γ A) (ihB : StageInv (A :: Γ) B) : StageInv Γ (.forallE A B) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.forallE_regular (.inl rfl)
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  have hBσ : A.subst σ :: Δ ⊢ B.subst σ.lift ≡ B.subst σ₂.lift : .sort v :=
    hB.subst' (Γ₀ := A.subst σ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hA hAσ.hasType.1)
  cases H with | bot => exact .bot | forallE hAint hdty hwf hNV hbody hle
  refine .forallE (ihA hΔ W hwρ hAint) hdty ?_ hNV (fun e he => ?_) ?_ ⟨u, hA⟩ ⟨v, hB⟩
  · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.defeqDF_l hΔ hBσ).hasType.2⟩, ?_, ?_, trivial⟩
    · exact hwf.2.2.1.conv ⟨u, hAσ.symm⟩
    refine (hwf.2.2.2.1.forget.retype ⟨u, hAσ⟩).name fun e he => ?_
    refine (hwf.2.2.2.1.canon e he).conv ⟨v, ?_⟩
    exact hAσ.hasType.2.instDF hΔ .sort (hAσ.defeqDF_l hΔ hBσ).symm
      (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
  · have hwe := hwf.2.2.2.1.1 e he
    have W' : Ctx.SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
    exact ihB hΔ W' (hwρ.push (u := e.inp.T) hwe.2.2.1) (hbody e he)
  exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨⟨u, hAσ⟩, v, hBσ⟩, .refl hwf.2.2.1.forget,
    .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)

theorem stage_sigma {Γ : List Term} {A B T : Term} (hAnn : Γ ⊢ .sigma A B : T)
    (ihA : StageInv Γ A) (ihB : StageInv (A :: Γ) B) : StageInv Γ (.sigma A B) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.sigma_regular (.inl rfl)
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  have hBσ : A.subst σ :: Δ ⊢ B.subst σ.lift ≡ B.subst σ₂.lift : .sort v :=
    hB.subst' (Γ₀ := A.subst σ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hA hAσ.hasType.1)
  cases H with | bot => exact .bot | sigma hAint hdty hwf hNV hbody hle
  refine .sigma (ihA hΔ W hwρ hAint) hdty ?_ hNV (fun e he => ?_) ?_ ⟨u, hA⟩ ⟨v, hB⟩
  · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.defeqDF_l hΔ hBσ).hasType.2⟩, ?_, ?_, trivial⟩
    · exact hwf.2.2.1.conv ⟨u, hAσ.symm⟩
    refine (hwf.2.2.2.1.forget.retype ⟨u, hAσ⟩).name fun e he => ?_
    refine (hwf.2.2.2.1.canon e he).conv ⟨v, ?_⟩
    exact hAσ.hasType.2.instDF hΔ .sort (hAσ.defeqDF_l hΔ hBσ).symm
      (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
  · have hwe := hwf.2.2.2.1.1 e he
    have W' : Ctx.SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
    exact ihB hΔ W' (hwρ.push (u := e.inp.T) hwe.2.2.1) (hbody e he)
  exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨⟨u, hAσ⟩, v, hBσ⟩, .refl hwf.2.2.1.forget,
    .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)

theorem stage_pair {Γ : List Term} {A B a b T : Term} (hAnn : Γ ⊢ .pair A B a b : T)
    (ihA : StageInv Γ A) (ihB : StageInv (A :: Γ) B) (iha : StageInv Γ a)
    (ihb : StageInv Γ b) : StageInv Γ (.pair A B a b) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨⟨u, hA⟩, _, hat, _⟩ := hAnn.pair_regular (.inl rfl)
  have hAσ : TyEq Δ (A.subst σ) (A.subst σ₂) := ⟨u, hA.subst' hΔ W⟩
  have haσ : Δ ⊢ a.subst σ ≡ a.subst σ₂ : A.subst σ := hat.subst' hΔ W
  cases H with
  | bot => exact .bot
  | @pair _ _ _ _ _ _ _ _ _ _ _ _ _ hainp hbout hAint hdty hslot hwf hcode hcty hle
  have hwf' := show Shape.WF (n := _+1) Δ (.pair (A.subst σ₂) (a.subst σ₂) ..) from
    ⟨hwf.1, hAσ.defeqDF (haσ.symm.trans haσ), hAσ.refl_r, hwf.2.2.2.1, hwf.2.2.2.2⟩
  have hle'₀ := show Shape.LE (n := _+1) Δ (.pair (A.subst σ) (a.subst σ) ..)
      (.pair (A.subst σ₂) (a.subst σ₂) ..) from
    ⟨.refl hwf.2.2.2.1, .refl hwf.2.2.2.2, hwf.1, hAσ, haσ⟩
  have W' : Ctx.SubstEq Δ (σ.cons (a.subst σ)) (σ₂.cons (a.subst σ₂)) (A :: Γ) :=
    .cons W hA haσ
  exact .pair (iha hΔ W hwρ hainp) (ihb hΔ W hwρ hbout) (ihA hΔ W hwρ hAint) hdty
    ((hslot.defeq hΔ haσ).conv hAσ.symm) hwf' (ihB hΔ W' (hwρ.push hainp.wf) hcode) hcty
    (hle.trans hΔ (TShape.LE.T.2 hle'₀)) ⟨u, hA⟩ hat

theorem stage_natCase {Γ : List Term} {C M a b T : Term} (hAnn : Γ ⊢ .natCase C M a b : T)
    (ihM : StageInv Γ M) (iha : StageInv Γ a) (ihb : StageInv (.nat :: Γ) b) :
    StageInv Γ (.natCase C M a b) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨hMt, _⟩ := hAnn.natCase_regular (.inl rfl)
  have hMσ : Δ ⊢ M.subst σ ≡ M.subst σ₂ : .nat := hMt.subst' hΔ W
  cases H with
  | bot => exact .bot
  | natCase_zero hM hz ha =>
    exact .natCase_zero (ihM hΔ W hwρ hM) (hMσ.symm.trans hz) (iha hΔ W hwρ ha) hMt
  | @natCase_succ _ _ _ _ _ _ _ _ _ v _ hM heq hbody
  refine .natCase_succ (ihM hΔ W hwρ hM) (hMσ.symm.trans heq) ?_ hMt
  have W' : Ctx.SubstEq Δ (σ.cons _) (σ₂.cons _) (.nat :: Γ) :=
    .cons W .nat (heq.succ_regular (.inr rfl))
  exact ihb hΔ W' (hwρ.push (u := v.T) hM.wf) hbody

/-- The tower is not structural in the term, so this one runs on the
derivation: each level's self-premise is the level below. -/
theorem stage_Y {Γ : List Term} {A b T : Term} (hAnn : Γ ⊢ .Y A b : T)
    (ihA : StageInv Γ A) (ihb : StageInv (A :: Γ) b) : StageInv Γ (.Y A b) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨⟨u, hA⟩, hYt, _⟩ := hAnn.Y_regular (.inl rfl)
  suffices key : ∀ {Γ₂ t' σ' ρ' m}, Interp Δ Γ₂ t' σ' ρ' m → ∀ {σ₃}, t' = .Y A b → Γ₂ = Γ →
      Ctx.SubstEq Δ σ' σ₃ Γ₂ → ρ'.WF Δ Γ₂ → Interp Δ Γ₂ (.Y A b) σ₃ ρ' m from
    key H rfl rfl W hwρ
  intro Γ₂ t' σ' ρ' m H σ₃ ht' hΓ₂ W₂ hwρ₂
  induction H generalizing σ₃ with
  | bot => exact .bot
  | @Y Γ₂ σ' ρ' m A₂ b₂ x d hx hAd hdty hslot hbody _ _ ihx => ?_
  | _ => simp at ht'
  cases ht'; subst hΓ₂
  have hYσ : Δ ⊢ (Term.Y A b).subst σ' ≡ (Term.Y A b).subst σ₃ : A.subst σ' :=
    hYt.subst' hΔ W₂
  have W' : Ctx.SubstEq Δ (σ'.cons ((Term.Y A b).subst σ'))
      (σ₃.cons ((Term.Y A b).subst σ₃)) (A :: Γ₂) := .cons W₂ hA hYσ
  refine .Y (ihx rfl rfl W₂ hwρ₂) (ihA hΔ W₂ hwρ₂ hAd) hdty ?_
    (ihb hΔ W' (hwρ₂.push hx.wf) hbody) ⟨u, hA⟩ hYt
  exact (hslot.defeq hΔ hYσ).conv (.symm ⟨u, hA.subst' hΔ W₂⟩)

theorem stage_id {Γ : List Term} {r u : Bool} {A a b : Term} (hA : Γ ⊢ A : .sort u)
    (hat : Γ ⊢ a : A) (hbt : Γ ⊢ b : A) : StageInv Γ (.id r A a b) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  cases H with | bot => exact .bot | id hle
  refine .id (hle.trans hΔ (TShape.LE.T.2 ?_)) ⟨u, hA⟩ hat hbt
  exact ⟨rfl, ⟨u, hA.subst' hΔ W⟩, hat.subst' hΔ W, hbt.subst' hΔ W⟩

theorem stage_tr {Γ : List Term} {r : Bool} {A a b C X Hp T : Term} (hAnn : Γ ⊢ .tr r A a b C X Hp : T)
    (ihA : StageInv Γ A) (iha : StageInv Γ a) (ihb : StageInv Γ b)
    (ihC : StageInv (A :: Γ) C) (ihX : StageInv Γ X) : StageInv Γ (.tr r A a b C X Hp) := by
  intro Δ σ σ₂ ρ hΔ W hwρ m H
  obtain ⟨⟨u, hA⟩, hat, hbt, hht, ⟨a₀, C₀, v₀, hx₀, ha₀, hC₀⟩, _⟩ := hAnn.tr_regular (.inl rfl)
  have hbσ : Δ ⊢ b.subst σ ≡ b.subst σ₂ : A.subst σ := hbt.subst' hΔ W
  have haσ : Δ ⊢ a.subst σ ≡ a.subst σ₂ : A.subst σ := hat.subst' hΔ W
  have WC : Ctx.SubstEq Δ (σ.cons (b.subst σ)) (σ₂.cons (b.subst σ₂)) (A :: Γ) :=
    .cons W hA hbσ
  cases H with | bot => exact .bot | tr hle hX ha hb hAint hslotv hC hcb hslotc hH heq
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  refine .tr hle (ihX hΔ W hwρ hX) (iha hΔ W hwρ ha) (ihb hΔ W hwρ hb) (ihA hΔ W hwρ hAint) ?_
    (ihC hΔ WC (hwρ.push ha.wf) hC) hcb ?_ (fun hr => ?_) ?_ ⟨u, hA⟩ hat hbt
  · exact (hslotv.defeq hΔ hbσ).conv (.symm ⟨u, hAσ⟩)
  · -- the two halves move along *different* equations here, so this one
    -- slot is rebuilt rather than transported
    refine ⟨?_, (hslotc.conv ⟨v₀, (hC₀.hasType.2.subst' hΔ WC).symm⟩).2⟩
    exact ((hslotc.conv (.tr_motive hΔ W.left hA ha₀ hC₀ heq)).defeq hΔ (hx₀.subst' hΔ W)).1
  · -- the proof's equation moves with the stage, retyped at the new one
    have hHσ := hht.subst' hΔ W
    have hId : Δ ⊢ .id true (A.subst σ) (a.subst σ) (b.subst σ) ≡
        .id true (A.subst σ₂) (a.subst σ₂) (b.subst σ₂) : .sort true :=
      .idDF hAσ haσ hbσ
    have hrefl : Δ ⊢ .refl true (a.subst σ) ≡ .refl true (a.subst σ₂) :
        .id true (A.subst σ) (a.subst σ) (b.subst σ) := by
      have hA1 := hAσ.hasType.1; have ha1 := haσ.hasType.1
      exact (IsDefEq.idDF hA1 ha1 heq).defeqDF
        (.reflDF hA1 haσ (IsDefEq.idDF (r := true) hA1 ha1 ha1))
    cases hr
    exact hId.defeqDF ((hHσ.symm.trans (hH rfl)).trans hrefl)
  have h1 : Δ ⊢ a.subst σ₂ ≡ b.subst σ₂ : A.subst σ := (haσ.symm.trans heq).trans hbσ
  exact (hA.subst' hΔ W).defeqDF h1

/-- **The graph combinator.**  Two graphs whose entries are approximants of
one body family `u ↦ ⟦t⟧(σ.cons u)` are coherent with each other, lifted to
any common level, provided the family's bundle holds (`hdir`).

This is the cross-pair argument of every binder's join, and the coherence
of a graph of a family's values (`graph_coherent`): for an entry pair with
definitionally equal labels both bodies are raised to the joined input,
and the bundle bounds them across the two substitutions the labels give. -/
theorem graph_cross {Γ Δ : List Term} {A t : Term} {σ ρ} {u : Bool} (hΔ : ⊢ Δ)
    (hAty : Γ ⊢ A : .sort u) (W : Ctx.SubstEq Δ σ σ Γ) (hwρ : Valuation.WF Δ Γ ρ)
    (hdir : SoundDir (A :: Γ) t)
    {n₁ n₂ k} (k₁ : n₁ ≤ k) (k₂ : n₂ ≤ k) {f₁ : ShapeFun n₁} {f₂ : ShapeFun n₂}
    (hent₁ : ∀ e ∈ f₁, Shape.WF Δ e.inp) (hent₂ : ∀ e ∈ f₂, Shape.WF Δ e.inp)
    (hbody₁ : ∀ e ∈ f₁, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    (hbody₂ : ∀ e ∈ f₂, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) :
    ShapeFun.Compat Shape.Compat Δ (A.subst σ)
      (ShapeFun.lift (Shape.lift k) f₁) (ShapeFun.lift (Shape.lift k) f₂) := by
  intro e he e' he' hlab hin
  obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
  obtain ⟨b, hb, rfl⟩ := ShapeFun.mem_lift.1 he'
  -- the two inputs, read at the common level, and their join
  have hwx₁ : TShape.WF Δ (Shape.T (a.inp.lift k)) := (Shape.lift_wf k₁).2 (hent₁ a ha)
  have hwx₂ : TShape.WF Δ (Shape.T (b.inp.lift k)) := (Shape.lift_wf k₂).2 (hent₂ b hb)
  have hcx : TShape.Compat Δ (Shape.T (a.inp.lift k)) (b.inp.lift k).T :=
    TShape.Compat.T.2 hin
  have hwxj := hwx₁.join hΔ hcx hwx₂
  have ⟨hjx₁, hjx₂⟩ := TShape.le_join hΔ hwx₁ hwx₂ hcx
  -- the label equation relates the two bodies' substitutions, and the
  -- bundle bounds them across it
  have Wab : Ctx.SubstEq Δ (σ.cons a.tm) (σ.cons b.tm) (A :: Γ) := .cons W hAty hlab.2
  have hB₁ := (hbody₁ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ,
    (TShape.LE.le_lift hΔ (m := a.inp.T) k₁ (hent₁ a ha)).trans hΔ hjx₁⟩)
  have hB₂ := (hbody₂ b hb).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ,
    (TShape.LE.le_lift hΔ (m := b.inp.T) k₂ (hent₂ b hb)).trans hΔ hjx₂⟩)
  obtain ⟨_, _, _, _, hs₁, hs₂⟩ := hdir hΔ Wab (hwρ.push hwxj) hB₁ hB₂
  exact (TShape.Compat.def k₁ k₂).1 (.of_common_upper hΔ (by assumption) hs₁ hs₂)

/-- **The lookup combinator.**  Looking a query up in a graph whose entries
are approximants of one body family `u ↦ ⟦t⟧(σ.cons u)` gives an
approximant of the family at the query, under the same hypothesis as
`graph_cross`: an entry is moved to the query along its label equation by
the bundle's stage invariance, and the lookup's joins are bounded by its
directedness. -/
theorem graph_lookup {Γ Δ : List Term} {A t : Term} {σ ρ} {u : Bool} (hΔ : ⊢ Δ)
    (hAty : Γ ⊢ A : .sort u) (W : Ctx.SubstEq Δ σ σ Γ) (hwρ : Valuation.WF Δ Γ ρ)
    (hdir : SoundDir (A :: Γ) t) {n} {g : ShapeFun n}
    (hbody : ∀ e ∈ g, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    {ty tm : Term} {x : TShape} (hx : TShape.WF Δ x)
    (hq : Δ ⊢ tm : ty) (hty : TyEq Δ ty (A.subst σ)) {c : TShape}
    (hc : TEvaluates Δ g ty tm x c) :
    Interp Δ (A :: Γ) t (σ.cons tm) (ρ.push x) c := by
  have Wtm : Ctx.SubstEq Δ (σ.cons tm) (σ.cons tm) (A :: Γ) := .cons W hAty (hty.defeqDF hq)
  induction hc with
  | bot => exact .bot
  | @entry ej hej hlabj hin =>
    obtain ⟨_, htmj⟩ := hlabj
    have W' : Ctx.SubstEq Δ (σ.cons ej.tm) (σ.cons tm) (A :: Γ) :=
      .cons W hAty (hty.defeqDF htmj)
    exact hdir.stage hΔ W' (hwρ.push hx) ((hbody ej hej).mono_val hΔ
      (Valuation.LE.push.2 ⟨.refl hwρ, hin⟩))
  | lower hle' _ ih => exact ih.mono hΔ hle'
  | join _ _ _ ih₁ ih₂ => exact (hdir.join hΔ Wtm (hwρ.push hx) ih₁ ih₂).2

/-- Directedness of a Π-type's interpretation: the `forallEDF` case of
`IsDefEq.dir`. -/
theorem sound_forallE_dir {Γ : List Term} {A B : Term} {u v : Bool}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B ≡ B : .sort v)
    (ihAdir : DirAt Γ A) (ihBdir : SoundDir (A :: Γ) B) :
    DirAt Γ (.forallE A B) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @forallE _ _ _ _ n₁ g₁ d₁ _ _ hA₁ hd₁ hwf₁ hNV₁ hbody₁ hle₁ hAt hBt
  cases h₂ with
  | bot =>
    refine ⟨_, TShape.WF.T.2 hwf₁, ?_, hle₁, TShape.bot_le' rfl⟩
    exact .forallE hA₁ hd₁ hwf₁ hNV₁ hbody₁ (.refl hwf₁) hAt hBt
  | @forallE _ _ _ _ n₂ g₂ d₂ _ _ hA₂ hd₂ hwf₂ hNV₂ hbody₂ hle₂
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have k₁ : n₁ ≤ max n₁ n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n₁ n₂ := Nat.le_max_right ..
  -- the joined domain, from `A`'s own directedness
  have ⟨hcd, hdj⟩ := ihAdir.join hΔ W hwρ hA₁ hA₂
  have hcd' : (d₁.lift (max n₁ n₂)).Compat Δ (d₂.lift (max n₁ n₂)) :=
    (TShape.Compat.def k₁ k₂).1 hcd
  have hwd₁ : d₁.WF Δ := hwf₁.2.2.1.forget
  have hwd₂ : d₂.WF Δ := hwf₂.2.2.1.forget
  have hwl₁ := (Shape.lift_wf k₁).2 hwd₁
  have hwl₂ := (Shape.lift_wf k₂).2 hwd₂
  have hwdj : ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).WF Δ := hwl₁.join hΔ hcd' hwl₂
  have hdj' : Interp Δ Γ A σ ρ
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T := hdj
  -- and its typing, from the two domains' own, joined at a *sort*
  have hdjty : TShape.HasType Δ
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T .type :=
    (hd₁.lift_subject hΔ k₁).join_sort hΔ rfl (hd₂.lift_subject hΔ k₂) hcd'
  have hled₁ : TShape.LE Δ (Shape.T d₁)
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T :=
    (TShape.LE.def hΔ k₁ (Nat.le_refl _)).2 <| by
      rw [Shape.lift_self]; exact (Shape.le_join hΔ hwl₁ hwl₂ hcd').1
  have hled₂ : TShape.LE Δ (Shape.T d₂)
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T :=
    (TShape.LE.def hΔ k₂ (Nat.le_refl _)).2 <| by
      rw [Shape.lift_self]; exact (Shape.le_join hΔ hwl₁ hwl₂ hcd').2
  -- each graph entry's input, typed at the joined domain
  have hdomj₁ e (he : e ∈ g₁) :
      TShape.Named Δ (Shape.T ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))))
        e.inp.T e.tm :=
    (hNV₁ e he).mono_r hΔ hled₁ hdjty
  have hdomj₂ e (he : e ∈ g₂) :
      TShape.Named Δ (Shape.T ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))))
        e.inp.T e.tm :=
    (hNV₂ e he).mono_r hΔ hled₂ hdjty
  -- **the cross pairs**
  have hcross : ShapeFun.Compat Shape.Compat Δ (A.subst σ)
      (ShapeFun.lift (Shape.lift (max n₁ n₂)) g₁)
      (ShapeFun.lift (Shape.lift (max n₁ n₂)) g₂) :=
    graph_cross hΔ hAty W hwρ ihBdir
      k₁ k₂ (fun e he => (hwf₁.2.2.2.1.1 e he).2.2.1) (fun e he => (hwf₂.2.2.2.1.1 e he).2.2.1)
      hbody₁ hbody₂
  -- the two Π-shapes are compatible, so their join is well formed
  obtain ⟨_, hAσ⟩ := hwf₁.1
  obtain ⟨_, hBσ⟩ := hwf₁.2.1
  have hcS : Shape.Compat (n := max n₁ n₂ + 1) Δ
      (.forallE (A.subst σ) (B.subst σ.lift) (d₁.lift (max n₁ n₂))
        (ShapeFun.lift (Shape.lift (max n₁ n₂)) g₁))
      (.forallE (A.subst σ) (B.subst σ.lift) (d₂.lift (max n₁ n₂))
        (ShapeFun.lift (Shape.lift (max n₁ n₂)) g₂)) :=
    ⟨.refl hAσ hBσ, hcd', hcross⟩
  have hwS₁ : Shape.WF Δ (Shape.lift (n := n₁+1) (max n₁ n₂ + 1)
      (.forallE (A.subst σ) (B.subst σ.lift) d₁ g₁)) :=
    (Shape.lift_wf (Nat.succ_le_succ k₁)).2 hwf₁
  have hwS₂ : Shape.WF Δ (Shape.lift (n := n₂+1) (max n₁ n₂ + 1)
      (.forallE (A.subst σ) (B.subst σ.lift) d₂ g₂)) :=
    (Shape.lift_wf (Nat.succ_le_succ k₂)).2 hwf₂
  have hwSJ : Shape.WF (n := max n₁ n₂ + 1) Δ
      (.forallE (A.subst σ) (B.subst σ.lift)
        ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂)))
        (ShapeFun.lift (Shape.lift (max n₁ n₂)) g₁ ++
          ShapeFun.lift (Shape.lift (max n₁ n₂)) g₂)) :=
    hwS₁.join hΔ hcS hwS₂
  refine ⟨_, TShape.WF.T.2 hwSJ, ?_, hle₁.trans hΔ ?_, hle₂.trans hΔ ?_⟩
  refine .forallE hdj' hdjty hwSJ ?_ ?_ (.refl hwSJ) ⟨u, hAty⟩ ⟨v, hB⟩
  · -- inputs typed at the joined domain, with their names
    intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₁ a ha).lift_subject hΔ (by omega)
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₂ a ha).lift_subject hΔ (by omega)
  · -- bodies
    intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΔ k₁ ((hbody₁ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩))
      exact TShape.LE.le_lift hΔ (m := a.inp.T) k₁ (hwf₁.2.2.2.1.1 a ha).2.2.1
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΔ k₂ ((hbody₂ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩))
      exact TShape.LE.le_lift hΔ (m := a.inp.T) k₂ (hwf₂.2.2.2.1.1 a ha).2.2.1
  · refine (TShape.LE.def hΔ (Nat.succ_le_succ k₁) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΔ hwS₁ hwS₂ hcS).1
  · refine (TShape.LE.def hΔ (Nat.succ_le_succ k₂) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΔ hwS₁ hwS₂ hcS).2

/-- Directedness of a Σ-type's interpretation: the `sigmaDF` case of
`IsDefEq.dir`.

The upper bound of two Σ-shapes has the same labels (both come from the
same term at the same stage), the domains joined by `A`'s directedness,
and the graphs appended.  All the content is the appended graph's
coherence, and there the cross pairs; see the section comment.  The
domain of the joined shape is a type because each domain is — the
`Interp.sigma` premise added for exactly this — and `HasType.join` at a
*sort* is available. -/
theorem sound_sigma_dir {Γ : List Term} {A B : Term} {u v : Bool}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B ≡ B : .sort v)
    (ihAdir : DirAt Γ A) (ihBdir : SoundDir (A :: Γ) B) :
    DirAt Γ (.sigma A B) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @sigma _ _ _ _ n₁ g₁ d₁ _ _ hA₁ hd₁ hwf₁ hNV₁ hbody₁ hle₁ hAt hBt
  cases h₂ with
  | bot =>
    refine ⟨_, TShape.WF.T.2 hwf₁, ?_, hle₁, TShape.bot_le' rfl⟩
    exact .sigma hA₁ hd₁ hwf₁ hNV₁ hbody₁ (.refl hwf₁) hAt hBt
  | @sigma _ _ _ _ n₂ g₂ d₂ _ _ hA₂ hd₂ hwf₂ hNV₂ hbody₂ hle₂
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have k₁ : n₁ ≤ max n₁ n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n₁ n₂ := Nat.le_max_right ..
  -- the joined domain, from `A`'s own directedness
  have ⟨hcd, hdj⟩ := ihAdir.join hΔ W hwρ hA₁ hA₂
  have hcd' : (d₁.lift (max n₁ n₂)).Compat Δ (d₂.lift (max n₁ n₂)) :=
    (TShape.Compat.def k₁ k₂).1 hcd
  have hwd₁ : d₁.WF Δ := hwf₁.2.2.1.forget
  have hwd₂ : d₂.WF Δ := hwf₂.2.2.1.forget
  have hwl₁ := (Shape.lift_wf k₁).2 hwd₁
  have hwl₂ := (Shape.lift_wf k₂).2 hwd₂
  have hwdj : ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).WF Δ := hwl₁.join hΔ hcd' hwl₂
  have hdj' : Interp Δ Γ A σ ρ
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T := hdj
  -- and its typing, from the two domains' own, joined at a *sort*
  have hdjty : TShape.HasType Δ
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T .type :=
    (hd₁.lift_subject hΔ k₁).join_sort hΔ rfl (hd₂.lift_subject hΔ k₂) hcd'
  have hled₁ : TShape.LE Δ (Shape.T d₁)
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T :=
    (TShape.LE.def hΔ k₁ (Nat.le_refl _)).2 <| by
      rw [Shape.lift_self]; exact (Shape.le_join hΔ hwl₁ hwl₂ hcd').1
  have hled₂ : TShape.LE Δ (Shape.T d₂)
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T :=
    (TShape.LE.def hΔ k₂ (Nat.le_refl _)).2 <| by
      rw [Shape.lift_self]; exact (Shape.le_join hΔ hwl₁ hwl₂ hcd').2
  -- each graph entry's input, typed at the joined domain
  have hdomj₁ e (he : e ∈ g₁) :
      TShape.Named Δ (Shape.T ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))))
        e.inp.T e.tm :=
    (hNV₁ e he).mono_r hΔ hled₁ hdjty
  have hdomj₂ e (he : e ∈ g₂) :
      TShape.Named Δ (Shape.T ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))))
        e.inp.T e.tm :=
    (hNV₂ e he).mono_r hΔ hled₂ hdjty
  -- **the cross pairs**
  have hcross : ShapeFun.Compat Shape.Compat Δ (A.subst σ)
      (ShapeFun.lift (.lift (max n₁ n₂)) g₁)
      (ShapeFun.lift (.lift (max n₁ n₂)) g₂) :=
    graph_cross hΔ hAty W hwρ ihBdir
      k₁ k₂ (fun e he => (hwf₁.2.2.2.1.1 e he).2.2.1) (fun e he => (hwf₂.2.2.2.1.1 e he).2.2.1)
      hbody₁ hbody₂
  -- the two Σ-shapes are compatible, so their join is well formed
  obtain ⟨_, hAσ⟩ := hwf₁.1
  obtain ⟨_, hBσ⟩ := hwf₁.2.1
  have hcS : Shape.Compat (n := max n₁ n₂ + 1) Δ
      (.sigma (A.subst σ) (B.subst σ.lift) (d₁.lift (max n₁ n₂))
        (ShapeFun.lift (.lift (max n₁ n₂)) g₁))
      (.sigma (A.subst σ) (B.subst σ.lift) (d₂.lift (max n₁ n₂))
        (ShapeFun.lift (.lift (max n₁ n₂)) g₂)) :=
    ⟨.refl hAσ hBσ, hcd', hcross⟩
  have hwS₁ : Shape.WF Δ (.lift (n := n₁+1) (max n₁ n₂ + 1)
      (.sigma (A.subst σ) (B.subst σ.lift) d₁ g₁)) :=
    (Shape.lift_wf (Nat.succ_le_succ k₁)).2 hwf₁
  have hwS₂ : Shape.WF Δ (.lift (n := n₂+1) (max n₁ n₂ + 1)
      (.sigma (A.subst σ) (B.subst σ.lift) d₂ g₂)) :=
    (Shape.lift_wf (Nat.succ_le_succ k₂)).2 hwf₂
  have hwSJ : Shape.WF (n := max n₁ n₂ + 1) Δ
      (.sigma (A.subst σ) (B.subst σ.lift)
        ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂)))
        (ShapeFun.lift (.lift (max n₁ n₂)) g₁ ++
          ShapeFun.lift (.lift (max n₁ n₂)) g₂)) :=
    hwS₁.join hΔ hcS hwS₂
  refine ⟨_, TShape.WF.T.2 hwSJ, ?_, hle₁.trans hΔ ?_, hle₂.trans hΔ ?_⟩
  refine .sigma hdj' hdjty hwSJ ?_ ?_ (.refl hwSJ) ⟨u, hAty⟩ ⟨v, hB⟩
  · -- inputs typed at the joined domain, with their names
    intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₁ a ha).lift_subject hΔ (by omega)
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₂ a ha).lift_subject hΔ (by omega)
  · -- bodies
    intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΔ k₁ ((hbody₁ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩))
      exact TShape.LE.le_lift hΔ (m := a.inp.T) k₁ (hwf₁.2.2.2.1.1 a ha).2.2.1
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΔ k₂ ((hbody₂ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩))
      exact TShape.LE.le_lift hΔ (m := a.inp.T) k₂ (hwf₂.2.2.2.1.1 a ha).2.2.1
  · refine (TShape.LE.def hΔ (Nat.succ_le_succ k₁) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΔ hwS₁ hwS₂ hcS).1
  · refine (TShape.LE.def hΔ (Nat.succ_le_succ k₂) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΔ hwS₁ hwS₂ hcS).2

/-- Directedness of a λ: the `lamDF` case of `IsDefEq.dir`.

The upper bound of two λ-shapes has one label (both come from the same
term at the same stage) and the graphs appended. -/
theorem sound_lam_dir {Γ : List Term} {A b : Term} {u : Bool}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u)
    (ihAdir : DirAt Γ A) (ihbdir : SoundDir (A :: Γ) b) :
    DirAt Γ (.lam A b) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @lam _ _ _ _ n₁ g₁ d₁ _ _ hA₁ hd₁ hwf₁ hNV₁ hbody₁ hle₁ hAt
  cases h₂ with
  | bot =>
    refine ⟨_, TShape.WF.T.2 hwf₁, ?_, hle₁, TShape.bot_le' rfl⟩
    exact .lam hA₁ hd₁ hwf₁ hNV₁ hbody₁ (.refl hwf₁) hAt
  | @lam _ _ _ _ n₂ g₂ d₂ _ _ hA₂ hd₂ hwf₂ hNV₂ hbody₂ hle₂
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have k₁ : n₁ ≤ max n₁ n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n₁ n₂ := Nat.le_max_right ..
  -- the joined domain shape, from `A`'s own directedness
  have ⟨hcd, hdj⟩ := ihAdir.join hΔ W hwρ hA₁ hA₂
  have hdjty : (d₁.join d₂).HasType Δ .type :=
    hd₁.join_sort' hΔ rfl hd₂ hcd
  have ⟨hled₁, hled₂⟩ := TShape.le_join hΔ hA₁.wf hA₂.wf hcd
  have hdomj₁ e (he : e ∈ g₁) : (d₁.join d₂).Named Δ e.inp.T e.tm :=
    (hNV₁ e he).mono_r hΔ hled₁ hdjty
  have hdomj₂ e (he : e ∈ g₂) : (d₁.join d₂).Named Δ e.inp.T e.tm :=
    (hNV₂ e he).mono_r hΔ hled₂ hdjty
  -- **the cross pairs**: the body at the join of two entries' inputs, a
  -- valuation that is well formed but not admissible
  -- **the cross pairs**
  have hcross : ShapeFun.Compat Shape.Compat Δ (A.subst σ)
      (ShapeFun.lift (.lift (max n₁ n₂)) g₁)
      (ShapeFun.lift (.lift (max n₁ n₂)) g₂) :=
    graph_cross hΔ hAty W hwρ ihbdir
      k₁ k₂ (fun e he => (hwf₁.2.2.1.1 e he).2.2.1) (fun e he => (hwf₂.2.2.1.1 e he).2.2.1)
      hbody₁ hbody₂
  -- the two λ-shapes are compatible, so their join is well formed
  have hcS : Shape.Compat (n := max n₁ n₂ + 1) Δ
      (.lam (A.subst σ) (ShapeFun.lift (.lift (max n₁ n₂)) g₁))
      (.lam (A.subst σ) (ShapeFun.lift (.lift (max n₁ n₂)) g₂)) :=
    ⟨hwf₁.dom, hcross⟩
  have hwS₁ : (Shape.lift (n := n₁+1) (max n₁ n₂ + 1) (.lam (A.subst σ) g₁)).WF Δ :=
    (Shape.lift_wf (Nat.succ_le_succ k₁)).2 hwf₁
  have hwS₂ : (Shape.lift (n := n₂+1) (max n₁ n₂ + 1) (.lam (A.subst σ) g₂)).WF Δ :=
    (Shape.lift_wf (Nat.succ_le_succ k₂)).2 hwf₂
  have hwSJ : Shape.WF (n := max n₁ n₂ + 1) Δ
      (.lam (A.subst σ) (ShapeFun.lift (Shape.lift (max n₁ n₂)) g₁ ++
        ShapeFun.lift (Shape.lift (max n₁ n₂)) g₂)) :=
    hwS₁.join hΔ hcS hwS₂
  refine ⟨_, TShape.WF.T.2 hwSJ, ?_, hle₁.trans hΔ ?_, hle₂.trans hΔ ?_⟩
  refine .lam hdj hdjty hwSJ ?_ ?_ (.refl hwSJ) ⟨u, hAty⟩
  · -- inputs typed at the joined domain, with their names
    intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₁ a ha).lift_subject hΔ (by omega)
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      exact (hdomj₂ a ha).lift_subject hΔ (by omega)
  · -- bodies
    intro e he
    match List.mem_append.1 he with
    | .inl he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΔ k₁ ((hbody₁ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩))
      exact TShape.LE.le_lift hΔ (m := a.inp.T) k₁ (hwf₁.2.2.1.1 a ha).2.2.1
    | .inr he =>
      obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
      refine Interp.lift hΔ k₂ ((hbody₂ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, ?_⟩))
      exact TShape.LE.le_lift hΔ (m := a.inp.T) k₂ (hwf₂.2.2.1.1 a ha).2.2.1
  · refine (TShape.LE.def hΔ (Nat.succ_le_succ k₁) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΔ hwS₁ hwS₂ hcS).1
  · refine (TShape.LE.def hΔ (Nat.succ_le_succ k₂) (Nat.le_refl _)).2 ?_
    rw [Shape.lift_self]; exact (Shape.le_join hΔ hwS₁ hwS₂ hcS).2

/-- Directedness of a pair: the `pairDF` case of `IsDefEq.dir`.

The upper bound has the components joined by their own directedness, the
name shared (the clause reads it off the term), and the codomain code
joined by the body's.  With the graph gone this is shorter than the λ
case: there are no entries to merge and no stage to move. -/
theorem dir_pair {Γ : List Term} {A B a b : Term}
    (ihA : DirAt Γ A) (ihB : DirAt (A :: Γ) B)
    (iha : DirAt Γ a) (ihb : DirAt Γ b) :
    DirAt Γ (.pair A B a b) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @pair _ _ _ _ n₁ x₁ y₁ d₁ c₁ _ _ _ _ ha₁ hb₁ hA₁ hd₁ hslot₁ hwf₁ hcode₁ hcty₁
      hlm₁ hAt hat
  cases h₂ with
  | bot =>
    refine ⟨_, hlm₁.wf, ?_, .refl hlm₁.wf, TShape.bot_le' rfl⟩
    exact .pair ha₁ hb₁ hA₁ hd₁ hslot₁ hwf₁ hcode₁ hcty₁ hlm₁ hAt hat
  | @pair _ _ _ _ n₂ x₂ y₂ d₂ c₂ _ _ _ _ ha₂ hb₂ hA₂ hd₂ hslot₂ hwf₂ hcode₂ hcty₂
      hlm₂
  have k₁ : n₁ ≤ max n₁ n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n₁ n₂ := Nat.le_max_right ..
  -- the components and the domain join, by their own directedness
  obtain ⟨hcx, hjx⟩ := iha.join hΔ W hwρ ha₁ ha₂
  obtain ⟨hcy, hjy⟩ := ihb.join hΔ W hwρ hb₁ hb₂
  obtain ⟨hcd, hjd⟩ := ihA.join hΔ W hwρ hA₁ hA₂
  have hdjty : (d₁.join d₂).HasType Δ .type :=
    hd₁.join_sort' hΔ rfl hd₂ hcd
  have ⟨hled₁, hled₂⟩ := TShape.le_join hΔ hA₁.wf hA₂.wf hcd
  obtain ⟨uA, hAσ⟩ := hwf₁.2.2.1
  -- the first components, lifted to the common level and joined
  have hcxl : TShape.Compat Δ (Shape.T (x₁.lift (max n₁ n₂)))
      (x₂.lift (max n₁ n₂)).T :=
    TShape.Compat.T.2 ((TShape.Compat.def k₁ k₂).1 hcx)
  have hcyl : TShape.Compat Δ (Shape.T (y₁.lift (max n₁ n₂)))
      (y₂.lift (max n₁ n₂)).T :=
    TShape.Compat.T.2 ((TShape.Compat.def k₁ k₂).1 hcy)
  have hwx₁ : TShape.WF Δ (Shape.T x₁) := TShape.WF.T.2 hwf₁.2.2.2.1
  have hwx₂ : TShape.WF Δ (Shape.T x₂) := TShape.WF.T.2 hwf₂.2.2.2.1
  have hcx' := (TShape.Compat.def k₁ k₂).1 hcx
  have hcy' := (TShape.Compat.def k₁ k₂).1 hcy
  have hlx₁ := (Shape.lift_wf k₁).2 hwf₁.2.2.2.1
  have hlx₂ := (Shape.lift_wf k₂).2 hwf₂.2.2.2.1
  have hly₁ := (Shape.lift_wf k₁).2 hwf₁.2.2.2.2
  have hly₂ := (Shape.lift_wf k₂).2 hwf₂.2.2.2.2
  -- the codes, read at the joined slot and joined there
  have hle₁ : (ρ.push x₁.T).LE Δ (A :: Γ)
      (ρ.push (x₁.T |>.join x₂.T)) :=
    Valuation.LE.push.2 ⟨.refl hwρ, (TShape.le_join hΔ hwx₁ hwx₂ hcx).1⟩
  have hle₂ : (ρ.push x₂.T).LE Δ (A :: Γ)
      (ρ.push (x₁.T |>.join x₂.T)) :=
    Valuation.LE.push.2 ⟨.refl hwρ, (TShape.le_join hΔ hwx₁ hwx₂ hcx).2⟩
  have hcode₁' := hcode₁.mono_val hΔ hle₁
  have hcode₂' := hcode₂.mono_val hΔ hle₂
  have Wcons : Ctx.SubstEq Δ (σ.cons (a.subst σ)) (σ.cons (a.subst σ)) (A :: Γ) := by
    obtain ⟨_, hAt⟩ := hAt
    exact .cons W hAt (hat.subst hΔ W)
  obtain ⟨hcc, hjc⟩ := ihB.join hΔ Wcons (hwρ.push (hwx₁.join hΔ hcx hwx₂)) hcode₁' hcode₂'
  have hwS : Shape.WF (n := max n₁ n₂ + 1) Δ
      (.pair (A.subst σ) (a.subst σ) (x₁.lift (max n₁ n₂) |>.join (x₂.lift (max n₁ n₂)))
        (y₁.lift (max n₁ n₂) |>.join (y₂.lift (max n₁ n₂)))) := by
    refine ⟨?_, hwf₁.2.1, hwf₁.2.2.1, ?_, ?_⟩
    · intro hb
      exact hwf₁.1 ⟨(Shape.lift_isBot k₁).1 hb.1.of_join_left,
        (Shape.lift_isBot k₁).1 hb.2.of_join_left⟩
    · exact hlx₁.join hΔ hcx' hlx₂
    · exact hly₁.join hΔ hcy' hly₂
  have hwS' : (Shape.T (n := max n₁ n₂ + 1) _).WF Δ := TShape.WF.T.2 hwS
  have hlex := Shape.le_join hΔ hlx₁ hlx₂ hcx'
  have hley := Shape.le_join hΔ hly₁ hly₂ hcy'
  refine ⟨_, hwS', ?_, ?_, ?_⟩
  · have hjx' : Interp Δ Γ a σ ρ
        ((x₁.lift (max n₁ n₂)).join (x₂.lift (max n₁ n₂))).T := by
      simpa [TShape.join_T] using hjx
    have hjy' : Interp Δ Γ b σ ρ
        ((y₁.lift (max n₁ n₂)).join (y₂.lift (max n₁ n₂))).T := by
      simpa [TShape.join_T] using hjy
    have hdomj : (d₁.join d₂).Named Δ
        ((x₁.lift (max n₁ n₂)).join (x₂.lift (max n₁ n₂))).T (a.subst σ) := by
      have hn₁ := (hslot₁.1.lift_subject hΔ k₁).mono_r hΔ hled₁ hdjty
      have hn₂ := (hslot₂.1.lift_subject hΔ k₂).mono_r hΔ hled₂ hdjty
      have hj := hn₁.join hΔ hcxl hn₂
      simpa [TShape.join_T] using hj
    have hjc' : Interp Δ (A :: Γ) B (σ.cons (a.subst σ))
        (ρ.push ((x₁.lift (max n₁ n₂)).join (x₂.lift (max n₁ n₂))).T) (c₁.join c₂) := by
      have heq : ((x₁.lift (max n₁ n₂)).join (x₂.lift (max n₁ n₂))).T
          = (Shape.T x₁).join (Shape.T x₂) := rfl
      rw [heq]; exact hjc
    have hctyj : (c₁.join c₂).Named Δ
        ((y₁.lift (max n₁ n₂)).join (y₂.lift (max n₁ n₂))).T none := by
      have hjcc := TShape.le_join hΔ hcode₁'.wf hcode₂'.wf hcc
      have hcj : (c₁.join c₂).HasType Δ .type :=
        hcty₁.hasType.isType.join_sort' hΔ rfl hcty₂.hasType.isType hcc
      have hn₁ := (hcty₁.lift_subject hΔ k₁).mono_r hΔ hjcc.1 hcj
      have hn₂ := (hcty₂.lift_subject hΔ k₂).mono_r hΔ hjcc.2 hcj
      have hj := hn₁.join hΔ hcyl hn₂
      simpa [TShape.join_T] using hj
    -- the code and the first component keep their names through the join
    have hdcj : (d₁.join d₂).WF Δ (A.subst σ) :=
      hslot₁.2.join hΔ hcd hslot₂.2
    exact .pair hjx' hjy' hjd hdjty ⟨hdomj, hdcj⟩ hwS hjc' hctyj (.refl hwS') hAt hat
  · refine hlm₁.trans hΔ ((TShape.LE.def hΔ (Nat.succ_le_succ k₁) (Nat.le_refl _)).2 ?_)
    rw [Shape.lift_self]
    have hl := (Shape.lift_wf (s := .pair ..) (Nat.succ_le_succ k₁)).2 hwf₁
    exact ⟨hlex.1, hley.1, hl.1, hl.2.2.1, hl.2.1⟩
  · refine hlm₂.trans hΔ ((TShape.LE.def hΔ (Nat.succ_le_succ k₂) (Nat.le_refl _)).2 ?_)
    rw [Shape.lift_self]
    have hl := (Shape.lift_wf (s := .pair ..) (Nat.succ_le_succ k₂)).2 hwf₂
    exact ⟨hlex.2, hley.2, hl.1, hl.2.2.1, hl.2.1⟩

/-- Above a λ-shape there is only a λ-shape. -/
theorem TShape.LE.lam_ub {Δ : List Term} {n} {A : Term} {g : ShapeFun n} {z : TShape}
    (h : LE Δ (Shape.T (n := n+1) (ShapeS.lam A g)) z) :
    ∃ (k : Nat) (A' : Term) (g' : ShapeFun k),
      z = Shape.T (n := k+1) (ShapeS.lam A' g') := by
  obtain ⟨j, t⟩ := z
  obtain ⟨M, _, _, h2⟩ := h.src_succ
  cases j with | zero => cases t <;> cases h2 | succ j
  cases t with | lam A' g' => exact ⟨j, A', g', rfl⟩ | _ => cases h2

/-- And its domain label is the same one. -/
theorem TShape.LE.lam_dom {Δ : List Term} {n k} {A A' : Term}
    {g : ShapeFun n} {g' : ShapeFun k}
    (h : LE Δ (Shape.T (n := n+1) (ShapeS.lam A g))
      (Shape.T (n := k+1) (ShapeS.lam A' g'))) : TyEq Δ A A' := by
  obtain ⟨M, _, _, h2⟩ := h.at_succ
  exact h2.2.2.2.1

/-- Directedness for `.app`: the `appDF` case of `IsDefEq.dir`. -/
theorem dir_app {Γ : List Term} {F a : Term}
    (ihF : DirAt Γ F) (iha : DirAt Γ a) : DirAt Γ (.app F a) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | app hF₁ ha₁ hev₁ hle₁ hty₁
  cases h₂ with
  | bot =>
    exact ⟨_, hle₁.wf, .app hF₁ ha₁ hev₁ hle₁ hty₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | app hF₂ ha₂ hev₂ hle₂
  -- one λ-shape above both, and one shape above both arguments
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihF hΔ W hwρ hF₁ hF₂
  obtain ⟨k, A, g, rfl⟩ := hz₁.lam_ub
  obtain ⟨x, hwx, hx, hx₁, hx₂⟩ := iha hΔ W hwρ ha₁ ha₂
  have hwg := hwz.2.2.1.forget
  have hout : ∀ e ∈ g, e.out.T.WF Δ := fun e he => (hwg.1 e he).2.2.2
  -- both lookups move into the big graph, at its label and its input
  have hmove {n'} {A' : Term} {g' : ShapeFun n'} {x' y' : TShape}
      (hF' : Interp Δ Γ F σ ρ (Shape.T (n := n'+1) (ShapeS.lam A' g')))
      (hz' : TShape.LE Δ (Shape.T (n := n'+1) (ShapeS.lam A' g'))
        (Shape.T (n := k+1) (ShapeS.lam A g)))
      (hx' : x'.LE Δ x)
      (hev : TEvaluates Δ g' A' (a.subst σ) x' y') :
      TEvaluates Δ g A (a.subst σ) x y' :=
    ((hev.trans hΔ (hz'.lam_decomp hΔ hwz (.refl hwg))).retype hz'.lam_dom).mono_inp hΔ hx'
  have hev₁' := hmove hF₁ hz₁ hx₁ hev₁
  have hev₂' := hmove hF₂ hz₂ hx₂ hev₂
  have hc := hev₁'.compat hΔ hwg.2 hwx hev₂'
  have hwy₁ := hev₁'.wf hΔ hout
  have hwy₂ := hev₂'.wf hΔ hout
  have hwy := hwy₁.join hΔ hc hwy₂
  have ⟨hly₁, hly₂⟩ := TShape.le_join hΔ hwy₁ hwy₂ hc
  refine ⟨_, hwy, ?_, hle₁.trans hΔ hly₁, hle₂.trans hΔ hly₂⟩
  exact .app hz hx (.join hc hev₁' hev₂') (.refl hwy) (hty₁.retype hz₁.lam_dom)

/-- Above a pair shape there is only a pair shape. -/
theorem TShape.LE.pair_ub {Δ : List Term} {n} {A a : Term} {x y : Shape n}
    {z : TShape} (h : (Shape.T (n := n+1) (.pair A a x y)).LE Δ z) :
    ∃ (k : Nat) (A' a' : Term) (x' y' : Shape k),
      z = Shape.T (n := k+1) (.pair A' a' x' y') := by
  obtain ⟨j, t⟩ := z
  obtain ⟨M, _, _, h2⟩ := h.src_succ
  cases j with | zero => cases t <;> cases h2 | succ j
  cases t with | pair A' a' x' y' => exact ⟨j, A', a', x', y', rfl⟩ | _ => cases h2

/-- And its domain label is the same one. -/
theorem TShape.LE.pair_dom {Δ : List Term} {n k} {A A' a a' : Term} {x y : Shape n}
    {x' y' : Shape k}
    (h : (Shape.T (n := n+1) (.pair A a x y)).LE Δ
      (Shape.T (n := k+1) (.pair A' a' x' y'))) : TyEq Δ A A' := by
  obtain ⟨M, _, _, h2⟩ := h.at_succ
  exact h2.2.2.2.1

/-- Directedness for `.fst`: the first component of the argument's own
upper bound, which is a pair shape because it is above one. -/
theorem dir_fst {Γ : List Term} {p : Term} (h : DirAt Γ p) : DirAt Γ (.fst p) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | fst hp₁ hle₁
  cases h₂ with
  | bot => exact ⟨_, hle₁.wf, .fst hp₁ hle₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | fst hp₂ hle₂
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := h hΔ W hwρ hp₁ hp₂
  obtain ⟨k, A', a', x', y', rfl⟩ := hz₁.pair_ub
  obtain ⟨_, _, hx₁, _⟩ := hz₁.pair_decomp hΔ
  obtain ⟨_, _, hx₂, _⟩ := hz₂.pair_decomp hΔ
  have hwx : TShape.WF Δ (Shape.T x') := TShape.WF.T.2 hwz.2.2.2.1
  exact ⟨x'.T, hwx, .fst hz (.refl hwx), hle₁.trans hΔ hx₁, hle₂.trans hΔ hx₂⟩

/-- Directedness for `.snd`: with the second component unconditional
this is `dir_fst`'s twin — the upper bound's own second component, with
the name moved to it by the order. -/
theorem dir_snd {Γ : List Term} {p : Term} (h : DirAt Γ p) : DirAt Γ (.snd p) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | snd hp₁ hlab₁ hle₁ hty₁
  cases h₂ with
  | bot =>
    exact ⟨_, hle₁.wf, .snd hp₁ hlab₁ hle₁ hty₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | snd hp₂ hlab₂ hle₂
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := h hΔ W hwρ hp₁ hp₂
  obtain ⟨k, A', a', x', y', rfl⟩ := hz₁.pair_ub
  obtain ⟨hA₁, ha₁, _, hy₁⟩ := hz₁.pair_decomp hΔ
  obtain ⟨_, _, _, hy₂⟩ := hz₂.pair_decomp hΔ
  have hwy : TShape.WF Δ (Shape.T y') := TShape.WF.T.2 hwz.2.2.2.2
  refine ⟨y'.T, hwy, ?_, hle₁.trans hΔ hy₁, hle₂.trans hΔ hy₂⟩
  refine .snd hz ?_ (.refl hwy) (hty₁.retype hz₁.pair_dom)
  exact hA₁.defeqDF (ha₁.symm.trans hlab₁)

/-- The canonical `id`-shape at a stage, and its well-formedness. -/
theorem Shape.WF.id_of {Γ Δ : List Term} {σ} {A a b : Term} {u : Bool} {r : Bool}
    (hΔ : ⊢ Δ) (W : Ctx.SubstEq Δ σ σ Γ)
    (hA : Γ ⊢ A : .sort u) (ha : Γ ⊢ a : A) (hb : Γ ⊢ b : A) :
    WF (n := 1) Δ (.id r (A.subst σ) (a.subst σ) (b.subst σ)) :=
  ⟨⟨u, hA.subst hΔ W⟩, ha.subst hΔ W, hb.subst hΔ W, trivial⟩

/-- Directedness for `.id`: the canonical shape bounds everything. -/
theorem dir_id {Γ : List Term} {A a b : Term} {u r : Bool}
    (hA : Γ ⊢ A : .sort u) (ha : Γ ⊢ a : A) (hb : Γ ⊢ b : A) :
    DirAt Γ (.id r A a b) := by
  intro Δ σ ρ hΔ W _ m₁ m₂ h₁ h₂
  have hw : (Shape.T (n := 1) (.id r (A.subst σ) (a.subst σ) (b.subst σ))).WF Δ :=
    .id_of hΔ W hA ha hb
  refine ⟨_, hw, .id (.refl hw) ⟨u, hA⟩ ha hb, ?_, ?_⟩
  · cases h₁ with | bot => exact TShape.bot_le' rfl | id hle => exact hle
  · cases h₂ with | bot => exact TShape.bot_le' rfl | id hle => exact hle

/-- Directedness for `.succ`: intgrah's `succ_isDirected`. -/
theorem dir_succ {Γ : List Term} {N : Term} (h : DirAt Γ N) : DirAt Γ (.succ N) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | succ hv₁ hle₁
  cases h₂ with
  | bot =>
    refine ⟨_, ?_, ?_, hle₁, TShape.bot_le' rfl⟩
    · exact hv₁.wf
    · exact .succ hv₁ (.refl hv₁.wf)
  | succ hv₂ hle₂
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := h hΔ W hwρ hv₁ hv₂
  refine ⟨_, ?_, ?_, hle₁.trans hΔ (hz₁.succ_of hΔ), hle₂.trans hΔ (hz₂.succ_of hΔ)⟩
  · exact hwz
  · exact .succ hz (.refl hwz)

/-- Above a `succ`-shape there is only a `succ`-shape. -/
theorem TShape.LE.succ_ub {Δ : List Term} {n} {v : Shape n} {z : TShape}
    (h : LE Δ (Shape.T (n := n+1) (ShapeS.succ v)) z) :
    ∃ (k : Nat) (w : Shape k), z = Shape.T (n := k+1) (ShapeS.succ w) := by
  obtain ⟨j, t⟩ := z
  obtain ⟨M, _, _, h2⟩ := h.src_succ
  cases j with | zero => cases t <;> cases h2 | succ j
  cases t with | succ w => exact ⟨j, w, rfl⟩ | _ => cases h2

/-- And the order between two of them is the order between their
predecessors: the converse of `TShape.LE.succ_of`. -/
theorem TShape.LE.succ_decomp {Δ : List Term} (hΔ : ⊢ Δ) {n k} {v : Shape n} {w : Shape k}
    (h : LE Δ (Shape.T (n := n+1) (ShapeS.succ v))
      (Shape.T (n := k+1) (ShapeS.succ w))) : LE Δ v.T w.T := by
  obtain ⟨M, hkM, hnM, h2⟩ := h.at_succ
  exact (TShape.LE.def hΔ (Nat.le_of_succ_le_succ hnM) hkM).2 h2

/-- No shape is above both `zero` and a `succ`. -/
theorem TShape.LE.zero_succ_absurd {Δ : List Term} {n} {v : Shape n} {z : TShape}
    (h₁ : TShape.zero.LE Δ z)
    (h₂ : LE Δ (Shape.T (n := n+1) (ShapeS.succ v)) z) : False := by
  obtain ⟨j, t⟩ := z
  obtain ⟨M, _, _, h2⟩ := h₁.src_succ
  obtain ⟨M', _, _, h2'⟩ := h₂.src_succ
  cases j with
  | zero => cases t <;> cases h2
  | succ j => cases t <;> first | exact h2.elim | cases h2'

/-- Directedness for `.natCase`.

Three cases have content.  Two `zero` branches join by `a`'s
directedness; a `zero` branch against a `succ` branch is impossible,
since `M` would have two incompatible interpretations (`zero_succ_absurd`)
and its own directedness says it does not; and two `succ` branches carry
two label terms for the body's binder, each `M[σ]`'s predecessor, which
`IsDefEq.succ_inj` identifies — that is the one place this needs a
syntactic inversion, and it is a syntactic theorem, not a consequence of
soundness. -/
theorem dir_natCase {Γ : List Term} {C M a b : Term} (hΓ : ⊢ Γ)
    (ihM : DirAt Γ M) (iha : DirAt Γ a) (ihb : SoundDir (.nat :: Γ) b) :
    DirAt Γ (.natCase C M a b) := by
  have hΓN : ⊢ (.nat :: Γ) := ⟨hΓ, _, .nat⟩
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | natCase_zero hM₁ hz₁ ha₁ hMt =>
    cases h₂ with
    | bot => exact ⟨_, ha₁.wf, .natCase_zero hM₁ hz₁ ha₁ hMt, .refl ha₁.wf, TShape.bot_le' rfl⟩
    | natCase_zero _ _ ha₂ =>
      obtain ⟨s, hws, hs, hs₁, hs₂⟩ := iha hΔ W hwρ ha₁ ha₂
      exact ⟨s, hws, .natCase_zero hM₁ hz₁ hs hMt, hs₁, hs₂⟩
    | natCase_succ hM₂ =>
      obtain ⟨_, hwz, _, hz₁, hz₂⟩ := ihM hΔ W hwρ hM₁ hM₂
      cases hz₁.zero_succ_absurd hz₂
  | @natCase_succ _ _ _ _ _ _ _ _ n₁ v₁ t₁ hM₁ heq₁ hbody₁ hMt
  cases h₂ with
  | bot =>
    refine ⟨_, hbody₁.wf, ?_, .refl hbody₁.wf, TShape.bot_le' rfl⟩
    exact .natCase_succ hM₁ heq₁ hbody₁ hMt
  | natCase_zero hM₂ =>
    obtain ⟨_, hwz, _, hz₁, hz₂⟩ := ihM hΔ W hwρ hM₁ hM₂
    cases hz₂.zero_succ_absurd hz₁
  | @natCase_succ _ _ _ _ _ _ _ _ n₂ v₂ t₂ hM₂ heq₂ hbody₂
  -- one `succ`-shape above both, so one slot above both predecessors
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihM hΔ W hwρ hM₁ hM₂
  obtain ⟨k, w, rfl⟩ := hz₁.succ_ub
  have hv₁ := hz₁.succ_decomp hΔ
  have hv₂ := hz₂.succ_decomp hΔ
  -- the two label terms are one, by `succ` injectivity
  have ht : Δ ⊢ t₂ ≡ t₁ : .nat := (heq₁.symm.trans heq₂).symm.succ_inj hΔ
  have Wcons : Ctx.SubstEq Δ (σ.cons t₂) (σ.cons t₁) (.nat :: Γ) := .cons W .nat ht
  -- both bodies at that one slot, and bounded across the label equation
  have hB₁ := hbody₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hv₁⟩)
  have hB₂ := hbody₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hv₂⟩)
  have hww : w.T.WF Δ := hwz
  obtain ⟨s, hws, _, hs, hs₂, hs₁⟩ := ihb hΔ Wcons (hwρ.push hww) hB₂ hB₁
  exact ⟨s, hws, .natCase_succ hz heq₁ hs hMt, hs₁, hs₂⟩

/-- Directedness for `.Y`.

The fixed point's rule refers to the relation it is defining, so the two
derivations are two towers of unfoldings and the argument is an induction
on the first one: its own sub-derivation's induction hypothesis, applied
to the second derivation's sub-derivation, gives a slot above both, and
the two bodies — which sit at those two slots and at *one* stage, since
the label term `(Y A b)[σ]` is the term itself and not a probe — join
there by the body's directedness.

No typing of the tower is used: `Interp.Y` carries none.  The two typing
hypotheses here are only to name the stage `σ.cons ((Y A b)[σ])` as a
substitution into `A :: Γ`, which is what lets the body's `DirAt` be
applied at all. -/
theorem dir_Y_aux {Δ : List Term} (hΔ : ⊢ Δ) {Γ : List Term} {t : Term} {σ ρ} {m₁ : TShape}
    (h₁ : Interp Δ Γ t σ ρ m₁) {A b : Term} (ht : t = .Y A b) (hwρ : ρ.WF Δ Γ)
    (WΓ : Ctx.SubstEq Δ σ σ Γ)
    (WY : Ctx.SubstEq Δ (σ.cons ((A.Y b).subst σ)) (σ.cons ((A.Y b).subst σ)) (A :: Γ))
    (ihA : DirAt Γ A) (ihb : DirAt (A :: Γ) b) {m₂} (h₂ : Interp Δ Γ t σ ρ m₂) :
    ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s := by
  induction h₁ generalizing m₂ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @Y _ _ _ _ _ _ _ _ hx₁ hA₁ hdty₁ hslotY₁ hbody₁ hAt hYt ihx₁ ihA₁ => ?_
  | _ => cases ht
  cases ht
  cases h₂ with
  | bot =>
    refine ⟨_, hbody₁.wf, ?_, .refl hbody₁.wf, TShape.bot_le' rfl⟩
    exact .Y hx₁ hA₁ hdty₁ hslotY₁ hbody₁ hAt hYt
  | @Y _ _ _ _ _ _ x₂ d₂ hx₂ hA₂ hdty₂ hslotY₂ hbody₂
  -- one tower above both, by the first derivation's own induction
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihx₁ rfl hwρ WΓ WY ihA ihb hx₂
  -- the slot is their *join*: it is below that bound, so it is an
  -- approximant too, and `Named` is closed under the join — which the
  -- clause needs, since `Adm` reads the slot hereditarily
  have hcj := TShape.Compat.of_common_upper hΔ hwz hz₁ hz₂
  have hwj := TShape.WF.join hΔ hcj hx₁.wf hx₂.wf
  have hjx := Interp.mono hΔ (TShape.join_le hΔ hz₁ hz₂) hz
  -- and their *codes* join too, by the annotation's own directedness
  obtain ⟨dc, hwdc, hdc, hdc₁, hdc₂⟩ := ihA hΔ WΓ hwρ hA₁ hA₂
  have hcd := TShape.Compat.of_common_upper hΔ hwdc hdc₁ hdc₂
  have hdcty := TShape.HasType.join_sort' hΔ rfl hdty₁ hdty₂ hcd
  have hdcI := Interp.mono hΔ (TShape.join_le hΔ hdc₁ hdc₂) hdc
  obtain ⟨c₁, c₂⟩ := TShape.le_join hΔ hdty₁.wf.1 hdty₂.wf.1 hcd
  have hjd := (hslotY₁.1.mono_r hΔ c₁ hdcty).join hΔ hcj (hslotY₂.1.mono_r hΔ c₂ hdcty)
  obtain ⟨j₁, j₂⟩ := TShape.le_join hΔ hx₁.wf hx₂.wf hcj
  have hB₁ := hbody₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, j₁⟩)
  have hB₂ := hbody₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, j₂⟩)
  obtain ⟨s, hws, hs, hs₁, hs₂⟩ := ihb hΔ WY (hwρ.push hwj) hB₁ hB₂
  -- the slot and the code keep their names through the join
  have hjc := TShape.WF.join hΔ hcd hslotY₁.2 hslotY₂.2
  exact ⟨s, hws, .Y hjx hdcI hdcty ⟨hjd, hjc⟩ hs hAt hYt, hs₁, hs₂⟩

theorem dir_Y {Γ : List Term} {A b : Term} {u : Bool} (hA : Γ ⊢ A : .sort u)
    (hY : Γ ⊢ .Y A b : A) (ihA : DirAt Γ A) (ihb : DirAt (A :: Γ) b) :
    DirAt Γ (.Y A b) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  exact dir_Y_aux hΔ h₁ rfl hwρ W (.cons W hA (hY.subst hΔ W)) ihA ihb h₂

/-- Directedness for `.refl`: every `refl`-approximant is below the one
`refl`-shape.  At `r = false` there is no `refl` rule and `cases` leaves
only `bot`. -/
theorem dir_refl {Γ : List Term} {a : Term} {r : Bool} : DirAt Γ (.refl r a) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  have hwz : TShape.WF Δ (Shape.T (n := 1) ShapeS.refl) := TShape.WF.T.2 trivial
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | refl hle₁
  cases h₂ with
  | bot => exact ⟨_, hle₁.wf, .refl hle₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | refl hle₂
  exact ⟨_, hwz, .refl (.refl hwz), hle₁.trans hΔ (.refl_of hΔ), hle₂.trans hΔ (.refl_of hΔ)⟩

/-- **Directedness for `.tr`** — the one case with a typing to maintain.
It goes through `TShape.HasType.join` directly, so join-closure of a
type's *extension* is never needed.

Everything in the `tr` clause is joined slotwise: the witness shape `v`
(which interprets both endpoints, so it is the *join*, not an upper
bound, taken twice), the type `vA`, the motive's value `cb` at the joined
slot, and the transported shape `m'`.  Three of the clause's premises are
typings, and each is a subject join at one type: `v` at `vA₁ ⊔ vA₂`, `cb`
at `type`, `m'` at `cb₁ ⊔ cb₂` — `TShape.HasType.join`, which is why this
case waited for it.  The proof premise is moved by `H`'s own
directedness: a shape above two `refl`s is a `refl`, above both
witnesses. -/
theorem dir_tr {Γ : List Term} {r : Bool} {A a b C X H : Term} {u : Bool}
    (hA : Γ ⊢ A : .sort u) (hb : Γ ⊢ b : A)
    (ihA : DirAt Γ A) (iha : DirAt Γ a) (ihb : DirAt Γ b)
    (ihC : DirAt (A :: Γ) C) (ihX : DirAt Γ X) :
    DirAt Γ (.tr r A a b C X H) := by
  intro Δ σ ρ hΔ W hwρ m₁ m₂ h₁ h₂
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, TShape.LE.refl h₂.wf⟩
  | tr hle₁ hX₁ ha₁ hb₁ hA₁ hslotv₁ hC₁ hcb₁ hslotc₁ hH₁ heq₁ hAt hat hbt
  cases h₂ with
  | bot =>
    refine ⟨_, hX₁.wf, ?_, hle₁, TShape.bot_le' rfl⟩
    exact .tr (.refl hX₁.wf) hX₁ ha₁ hb₁ hA₁ hslotv₁ hC₁ hcb₁ hslotc₁ hH₁ heq₁ hAt hat hbt
  | tr hle₂ hX₂ ha₂ hb₂ hA₂ hslotv₂ hC₂ hcb₂ hslotc₂ hH₂
  -- the witness: the join interprets both endpoints
  have ⟨hcv, hav⟩ := iha.join hΔ W hwρ ha₁ ha₂
  have ⟨_, hbv⟩ := ihb.join hΔ W hwρ hb₁ hb₂
  have hwv := TShape.WF.join hΔ hcv ha₁.wf ha₂.wf
  have hvle := TShape.le_join hΔ ha₁.wf ha₂.wf hcv
  -- its type
  have ⟨hcA, hAv⟩ := ihA.join hΔ W hwρ hA₁ hA₂
  have hvA₁ := hslotv₁.1.hasType.isType
  have hvA₂ := hslotv₂.1.hasType.isType
  have hvAty := TShape.HasType.join hΔ hcA (.of_isType hvA₁) (.of_isType hvA₂)
  have hvAle := TShape.le_join hΔ hvA₁.wf.1 hvA₂.wf.1 hcA
  have hty := (hslotv₁.1.mono_r hΔ hvAle.1 hvAty).join hΔ hcv (hslotv₂.1.mono_r hΔ hvAle.2 hvAty)
  -- the motive, at the joined slot
  have WA : Ctx.SubstEq Δ (σ.cons (b.subst σ)) (σ.cons (b.subst σ)) (A :: Γ) :=
    .cons W hA (hb.subst hΔ W)
  have hC₁' := hC₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hvle.1⟩)
  have hC₂' := hC₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hvle.2⟩)
  have ⟨hccb, hcbv⟩ := ihC.join hΔ WA (hwρ.push hwv) hC₁' hC₂'
  have hcbty := TShape.HasType.join hΔ hccb (.of_isType hcb₁) (.of_isType hcb₂)
  have hcble := TShape.le_join hΔ hcb₁.wf.1 hcb₂.wf.1 hccb
  -- the transported shape
  have ⟨hcm, hXv⟩ := ihX.join hΔ W hwρ hX₁ hX₂
  have hm'ty :=
    (hslotc₁.1.mono_r hΔ hcble.1 hcbty).join hΔ hcm (hslotc₂.1.mono_r hΔ hcble.2 hcbty)
  have hm'le := TShape.le_join hΔ hslotc₁.1.hasType.wf.1 hslotc₂.1.hasType.wf.1 hcm
  -- and the proof premise, by `H`'s own directedness
  have hwm' := TShape.WF.join hΔ hcm hslotc₁.1.hasType.wf.1 hslotc₂.1.hasType.wf.1
  -- the slot and its type keep their names through the joins
  have hvcj := TShape.WF.join hΔ hcA hslotv₁.2 hslotv₂.2
  have hcbcj := TShape.WF.join hΔ hccb hslotc₁.2 hslotc₂.2
  refine ⟨_, hwm', ?_, hle₁.trans hΔ hm'le.1, hle₂.trans hΔ hm'le.2⟩
  exact .tr (.refl hwm') hXv hav hbv hAv ⟨hty, hvcj⟩ hcbv hcbty ⟨hm'ty, hcbcj⟩ hH₁ heq₁ hAt hat hbt

/-- **Directedness**, its own induction on typing.

Every non-congruence rule is an identity on the two conclusions: the
structural rules permute them, `defeqDF` changes only the type, and the
computation rules carry typings of both sides (intgrah's
`of_typings` observation), so their conclusions are their premises'.  Only
one case per term former has content, and each is the corresponding
`isDirected` lemma of intgrah's. -/
theorem IsDefEq.dir {Γ : List Term} {t t' A : Term}
    (hΓ : ⊢ Γ) (H : Γ ⊢ t ≡ t' : A) : SoundDir Γ t ∧ SoundDir Γ t' := by
  induction H with
  -- structural: pure bookkeeping
  | symm _ ih => exact ⟨(ih hΓ).2, (ih hΓ).1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | trans' _ _ ih₁ ih₂ => exact ⟨(ih₁ hΓ).1, (ih₂ hΓ).2⟩
  | defeqDF _ _ _ ih => exact ih hΓ
  -- atoms: the canonical shape bounds everything
  | sort => exact and_self_iff.2 <| .mk (dir_atom Interp.le_sort (fun h => .sort h) trivial) stage_sort
  | unit => exact and_self_iff.2 <| .mk (dir_atom Interp.le_unit (fun h => .unit h) trivial) stage_unit
  | nat => exact and_self_iff.2 <| .mk (dir_atom Interp.le_nat (fun h => .nat h) trivial) stage_nat
  | zero => exact and_self_iff.2 <| .mk (dir_atom Interp.le_zero (fun h => .zero h) trivial) stage_zero
  | star => exact and_self_iff.2 <| .mk (dir_of_bot fun .bot => rfl) (stage_of_bot fun .bot => rfl)
  -- Π: intgrah's `pi_isDirected`, the cross pairs by `graph_cross`
  | forallEDF hAA' hB hB' ihA ihB ihB' =>
    have hH := IsDefEq.forallEDF hAA' hB hB'
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.1⟩
    have hΓA' : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.2⟩
    exact ⟨
      .mk (sound_forallE_dir hΓ hAA'.hasType.1 hB.hasType.1 (ihA hΓ).1.diag (ihB hΓA).1)
        (stage_forallE hH.hasType.1 (ihA hΓ).1.stage (ihB hΓA).1.stage),
      .mk (sound_forallE_dir hΓ hAA'.hasType.2 hB'.hasType.2 (ihA hΓ).2.diag (ihB' hΓA').2)
        (stage_forallE hH.hasType.2 (ihA hΓ).2.stage (ihB' hΓA').2.stage)⟩
  -- `bvar` reads the slot's well-formedness off `Valuation.WF`; the rest
  -- are one per term former, each intgrah's `*_isDirected`
  | bvar h => exact and_self_iff.2 (.mk (dir_bvar h) stage_bvar)
  -- the λ-shape's domain label is what makes this one standalone
  -- (`design.md` §1)
  | appDF _ _ _ _ _ _ _ ihf iha =>
    exact ⟨.mk (dir_app (ihf hΓ).1.diag (iha hΓ).1.diag) (stage_app (ihf hΓ).1.stage (iha hΓ).1.stage),
      .mk (dir_app (ihf hΓ).2.diag (iha hΓ).2.diag) (stage_app (ihf hΓ).2.stage (iha hΓ).2.stage)⟩
  -- λ: Π's argument, with the body in place of the codomain
  | lamDF hAA' hB hbody hbody' hPi ihA _ ihb ihb' =>
    have hH := IsDefEq.lamDF hAA' hB hbody hbody' hPi
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.1⟩
    have hΓA' : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.2⟩
    exact ⟨
      .mk (sound_lam_dir hΓ hAA'.hasType.1 (ihA hΓ).1.diag (ihb hΓA).1)
        (stage_lam hH.hasType.1 (ihA hΓ).1.stage (ihb hΓA).1.stage),
      .mk (sound_lam_dir hΓ hAA'.hasType.2 (ihA hΓ).2.diag (ihb' hΓA').2)
        (stage_lam hH.hasType.2 (ihA hΓ).2.stage (ihb' hΓA').2.stage)⟩
  | sigmaDF hAA' hB hB' ihA ihB ihB' =>
    have hH := IsDefEq.sigmaDF hAA' hB hB'
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.1⟩
    have hΓA' : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.2⟩
    exact ⟨
      .mk (sound_sigma_dir hΓ hAA'.hasType.1 hB.hasType.1 (ihA hΓ).1.diag (ihB hΓA).1)
        (stage_sigma hH.hasType.1 (ihA hΓ).1.stage (ihB hΓA).1.stage),
      .mk (sound_sigma_dir hΓ hAA'.hasType.2 hB'.hasType.2 (ihA hΓ).2.diag (ihB' hΓA').2)
        (stage_sigma hH.hasType.2 (ihA hΓ).2.stage (ihB' hΓA').2.stage)⟩
  | pairDF hAA' hB hB' haa' hbb' hBi hS ihA ihB ihB' iha ihb =>
    have hH := IsDefEq.pairDF hAA' hB hB' haa' hbb' hBi hS
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.1⟩
    have hΓA' : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.2⟩
    exact ⟨
      .mk (dir_pair (ihA hΓ).1.diag (ihB hΓA).1.diag (iha hΓ).1.diag (ihb hΓ).1.diag)
        (stage_pair hH.hasType.1 (ihA hΓ).1.stage (ihB hΓA).1.stage (iha hΓ).1.stage
          (ihb hΓ).1.stage),
      .mk (dir_pair (ihA hΓ).2.diag (ihB' hΓA').2.diag (iha hΓ).2.diag (ihb hΓ).2.diag)
        (stage_pair hH.hasType.2 (ihA hΓ).2.stage (ihB' hΓA').2.stage (iha hΓ).2.stage
          (ihb hΓ).2.stage)⟩
  | fstDF _ _ _ _ _ ih =>
    exact ⟨.mk (dir_fst (ih hΓ).1.diag) (stage_fst (ih hΓ).1.stage),
      .mk (dir_fst (ih hΓ).2.diag) (stage_fst (ih hΓ).2.stage)⟩
  | sndDF _ _ _ _ _ _ ih =>
    exact ⟨.mk (dir_snd (ih hΓ).1.diag) (stage_snd (ih hΓ).1.stage),
      .mk (dir_snd (ih hΓ).2.diag) (stage_snd (ih hΓ).2.stage)⟩
  | succDF _ ih =>
    exact ⟨.mk (dir_succ (ih hΓ).1.diag) (stage_succ (ih hΓ).1.stage),
      .mk (dir_succ (ih hΓ).2.diag) (stage_succ (ih hΓ).2.stage)⟩
  | natCaseDF hCC' hMM' haa' hbb' hCM _ ihM iha ihb =>
    have hH := IsDefEq.natCaseDF hCC' hMM' haa' hbb' hCM
    have hΓN : ⊢ (.nat :: _) := ⟨hΓ, _, .nat⟩
    exact ⟨
      .mk (dir_natCase hΓ (ihM hΓ).1.diag (iha hΓ).1.diag (ihb hΓN).1)
        (stage_natCase hH.hasType.1 (ihM hΓ).1.stage (iha hΓ).1.stage (ihb hΓN).1.stage),
      .mk (dir_natCase hΓ (ihM hΓ).2.diag (iha hΓ).2.diag (ihb hΓN).2)
        (stage_natCase hH.hasType.2 (ihM hΓ).2.stage (iha hΓ).2.stage (ihb hΓN).2.stage)⟩
  | idDF hAA' haa' hbb' ihA iha ihb =>
    exact ⟨.mk (dir_id hAA'.hasType.1 haa'.hasType.1 hbb'.hasType.1)
        (stage_id hAA'.hasType.1 haa'.hasType.1 hbb'.hasType.1),
      .mk (dir_id hAA'.hasType.2 (hAA'.defeqDF haa'.hasType.2) (hAA'.defeqDF hbb'.hasType.2))
        (stage_id hAA'.hasType.2 (hAA'.defeqDF haa'.hasType.2) (hAA'.defeqDF hbb'.hasType.2))⟩
  | reflDF => exact ⟨.mk dir_refl stage_refl, .mk dir_refl stage_refl⟩
  -- the one case with a typing to maintain: two transports are typed at
  -- two approximants of the motive, and the witness above both has to be
  -- typed at the motive above both (`dir_tr` does this with the subject
  -- join).  Every other case is an upper bound
  -- with no typing to preserve, which is why they run under
  -- `Valuation.WF` with no admissibility in sight
  | trDF hAA' haa' hbb' hC hC' hxx' hhh' hCb hId ihA iha ihb ihC ihC' ihx ihh =>
    have hH := IsDefEq.trDF hAA' haa' hbb' hC hC' hxx' hhh' hCb hId
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.1⟩
    have hΓA' : ⊢ (_ :: _) := ⟨hΓ, _, hAA'.hasType.2⟩
    refine ⟨.mk ?_ ?_, .mk ?_ ?_⟩
    · exact dir_tr hAA'.hasType.1 hbb'.hasType.1 (ihA hΓ).1.diag (iha hΓ).1.diag (ihb hΓ).1.diag
        (ihC hΓA).1.diag (ihx hΓ).1.diag
    · exact stage_tr hH.hasType.1 (ihA hΓ).1.stage (iha hΓ).1.stage (ihb hΓ).1.stage
        (ihC hΓA).1.stage (ihx hΓ).1.stage
    · exact dir_tr hAA'.hasType.2 (hAA'.defeqDF hbb'.hasType.2) (ihA hΓ).2.diag (iha hΓ).2.diag
        (ihb hΓ).2.diag (ihC' hΓA').2.diag (ihx hΓ).2.diag
    · exact stage_tr hH.hasType.2 (ihA hΓ).2.stage (iha hΓ).2.stage (ihb hΓ).2.stage
        (ihC' hΓA').2.stage (ihx hΓ).2.stage
  -- the fixed point: an induction on the tower of unfoldings, inside
  | YDF h1 h2 h3 ihA ihb ihb' =>
    have hY := YDF h1 h2 h3
    have hΓA : ⊢ (_ :: _) := ⟨hΓ, _, h1.hasType.1⟩
    have hΓA' : ⊢ (_ :: _) := ⟨hΓ, _, h1.hasType.2⟩
    exact ⟨.mk (dir_Y h1.hasType.1 hY.hasType.1 (ihA hΓ).1.diag (ihb hΓA).1.diag)
        (stage_Y hY.hasType.1 (ihA hΓ).1.stage (ihb hΓA).1.stage),
      .mk (dir_Y h1.hasType.2 (h1.defeqDF hY.hasType.2) (ihA hΓ).2.diag (ihb' hΓA').2.diag)
        (stage_Y hY.hasType.2 (ihA hΓ).2.stage (ihb' hΓA').2.stage)⟩
  -- the computation rules are padded with typings of both sides, so each
  -- of these is its two premises' conclusions
  | beta _ _ _ _ _ _ _ _ ih₃ ih₄ => exact ⟨(ih₃ hΓ).1, (ih₄ hΓ).1⟩
  | eta _ _ ih₁ ih₂ => exact ⟨(ih₂ hΓ).1, (ih₁ hΓ).1⟩
  | unit_eta _ ih =>
    exact ⟨.mk (dir_of_bot fun .bot => rfl) (stage_of_bot fun .bot => rfl), (ih hΓ).1⟩
  | pair_fst _ _ _ _ _ _ _ ih₃ _ ih₅ => exact ⟨(ih₅ hΓ).1, (ih₃ hΓ).1⟩
  | pair_snd _ _ _ _ _ _ _ _ ih₄ ih₅ => exact ⟨(ih₅ hΓ).1, (ih₄ hΓ).1⟩
  | fst_snd _ _ ih₁ ih₂ => exact ⟨(ih₂ hΓ).1, (ih₁ hΓ).1⟩
  | natCase_zero _ _ _ _ _ ih₂ _ ih₄ => exact ⟨(ih₄ hΓ).1, (ih₂ hΓ).1⟩
  | natCase_succ _ _ _ _ _ _ _ _ _ _ ih₅ ih₆ => exact ⟨(ih₅ hΓ).1, (ih₆ hΓ).1⟩
  | Y_unfold _ _ _ _ _ _ ih₃ ih₄ => exact ⟨(ih₃ hΓ).1, (ih₄ hΓ).1⟩
  | tr_refl _ _ _ _ _ _ _ _ ih₄ ih₅ => exact ⟨(ih₅ hΓ).1, (ih₄ hΓ).1⟩
  | proofIrrel _ _ _ _ ih₂ ih₃ => exact ⟨(ih₂ hΓ).1, (ih₃ hΓ).1⟩

/-- **Stage invariance of a well-typed term**, at a well-formed
valuation: the bundle's second projection. -/
theorem IsDefEq.stage {Γ : List Term} {t t' A : Term} (hΓ : ⊢ Γ)
    (H : Γ ⊢ t ≡ t' : A) {Δ : List Term} {σ σ' : Subst} (hΔ : ⊢ Δ)
    (W : Ctx.SubstEq Δ σ σ' Γ) {ρ m} (hρ : ρ.WF Δ Γ) (h : Interp Δ Γ t σ ρ m) :
    Interp Δ Γ t σ' ρ m :=
  (H.dir hΓ).1.stage hΔ W hρ h

/-- **Every in-range slot of a typed substitution is directed.**  The
stage types the slot, so `IsDefEq.dir` applies.  Out of range there is
nothing to say and nothing asks, which is why none of the substitution
lemmas carries a directedness premise: the stage's typing is already on
all of them. -/
theorem Ctx.SubstEq.dir {Γ Γ' : List Term} {θ : Subst} (hΓ' : ⊢ Γ')
    (Wθ : SubstEq Γ' θ θ Γ) {i A} (hlk : Lookup Γ i A) : SoundDir Γ' (θ i) :=
  ((Wθ.lookup hlk).dir hΓ').1

theorem Valuation.Approx.join {Δ Γ Γ' : List Term} {θ σ ρ ρ₁ ρ₂} (hΔ : ⊢ Δ)
    (W : Ctx.SubstEq Δ σ σ Γ') (hwρ : WF Δ Γ' ρ) (hΓ' : ⊢ Γ')
    (Wθ : Ctx.SubstEq Γ' θ θ Γ)
    (h₁ : Approx Δ Γ' Γ θ σ ρ ρ₁) (h₂ : Approx Δ Γ' Γ θ σ ρ ρ₂) :
    Approx Δ Γ' Γ θ σ ρ (ρ₁.join ρ₂) ∧
      LE Δ Γ ρ₁ (ρ₁.join ρ₂) ∧ LE Δ Γ ρ₂ (ρ₁.join ρ₂) := by
  have key {{i A}} (hlk : Lookup Γ i A) : Interp Δ Γ' (θ i) σ ρ ((ρ₁.join ρ₂) i) ∧
      TShape.LE Δ (ρ₁ i) ((ρ₁.join ρ₂) i) ∧ TShape.LE Δ (ρ₂ i) ((ρ₁.join ρ₂) i) := by
    obtain ⟨hc, hj⟩ := (Wθ.dir hΓ' hlk).join hΔ W hwρ (h₁ hlk) (h₂ hlk)
    obtain ⟨hl₁, hl₂⟩ := TShape.le_join hΔ (h₁ hlk).wf (h₂ hlk).wf hc
    exact ⟨hj, hl₁, hl₂⟩
  exact ⟨fun {_ _} hlk => (key hlk).1, fun {_ _} hlk => (key hlk).2.1,
    fun {_ _} hlk => (key hlk).2.2⟩

/-- And a list of them folds to one. -/
theorem Valuation.Approx.foldr {Δ Γ Γ' : List Term} {θ σ ρ} (hΔ : ⊢ Δ)
    (W : Ctx.SubstEq Δ σ σ Γ') (hwρ : WF Δ Γ' ρ) (hΓ' : ⊢ Γ')
    (Wθ : Ctx.SubstEq Γ' θ θ Γ) {l : List Valuation}
    (h : ∀ ρ' ∈ l, Approx Δ Γ' Γ θ σ ρ ρ') :
    Approx Δ Γ' Γ θ σ ρ (l.foldr Valuation.join Valuation.nil) ∧
      ∀ ρ' ∈ l, ρ'.LE Δ Γ (l.foldr .join .nil) := by
  induction l with | nil => exact ⟨nil, by simp⟩ | cons ρ₀ l ih
  obtain ⟨hrest, hle⟩ := ih (fun ρ' hρ' => h ρ' (by simp [hρ']))
  obtain ⟨hj, hl₁, hl₂⟩ := join hΔ W hwρ hΓ' Wθ (h ρ₀ (by simp)) hrest
  refine ⟨hj, fun ρ' hρ' => ?_⟩
  match List.mem_cons.1 hρ' with
  | .inl rfl => exact hl₁
  | .inr hm => exact fun {_ _} hlk => (hle ρ' hm hlk).trans hΔ (hl₂ hlk)

/-- Directedness over a list: finitely many approximants of one term have
one above them all.  `DirAt.join` iterated, with `⊥` at the empty
list — what η needs, since the expansion's graph is finite.

Takes the term's typing rather than its directedness, so that callers
outside this file never have to name `DirAt`. -/
theorem Interp.list_ub {Δ Γ : List Term} {t T σ ρ} (hΓ : ⊢ Γ) (ht : Γ ⊢ t : T)
    (hΔ : ⊢ Δ) (W : Ctx.SubstEq Δ σ σ Γ) (hρ : ρ.WF Δ Γ)
    {α : Type} {ms : α → TShape} (l : List α) (hl : ∀ a ∈ l, Interp Δ Γ t σ ρ (ms a)) :
    ∃ s, s.WF Δ ∧ Interp Δ Γ t σ ρ s ∧ ∀ a ∈ l, (ms a).LE Δ s := by
  induction l with | nil => exact ⟨.bot, trivial, .bot, nofun⟩ | cons a l ih
  obtain ⟨s, hws, hs, hle⟩ := ih (fun b hb => hl b (.tail _ hb))
  have ha := hl a (.head _)
  obtain ⟨hc, hj⟩ := (ht.dir hΓ).1.join hΔ W hρ ha hs
  obtain ⟨hla, hls⟩ := TShape.le_join hΔ ha.wf hws hc
  refine ⟨_, ha.wf.join hΔ hc hws, hj, fun b hb => ?_⟩
  cases hb with
  | head => exact hla
  | tail _ hb => exact (hle b hb).trans hΔ hls
