import DomainSemantics.Interp

/-! # Directedness and stage invariance

Two approximants of a well-typed term, at two definitionally equal
admissible substitutions, have a common upper bound that is an
approximant at both (`SoundDir`).  At one substitution this is
directedness, intgrah's `HasIdeality`, which lets the approximant set be
read as an ideal; with `⊥` as one of the two it is stage invariance
(`StageInv`), which his quotient gives for free.

The induction is `IsDefEq.sound`, whose `dir` field is the bundle; this
file has its cases.  Each rule's case is a directedness lemma (`DirAt`,
at one substitution) and a stage lemma (`StageInv`), combined by
`SoundDir.mk`; a binder's directedness reads its body's whole bundle,
through `graph_cross`.

The stages are admissible, so a recursive call under a binder is at a
stage extended by a *slot*: a joined argument, named at a joined
approximant of the annotation, whose code is the two clauses' domain
codes joined (`TShape.WF.join`, `Adm.cons_slot`).  A lemma that joins approximants of a
substituted term takes the substitution's directedness (`Subst.Dir`). -/

namespace DomainSemantics

/-- Directedness of the approximant set at one admissible substitution:
his `HasIdeality`.

It cannot be about raw terms, because joining two λ-shapes appends their
graphs and the `lam` rule demands the result well formed, whose coherence
conjunct includes the cross pairs: entries of the two graphs whose labels
are definitionally equal must have compatible outputs.  Discharging that
relates the two bodies' substitutions by the label equation, and that is
a *typed* substitution equality, so the binder's annotation has to be
typed, which a raw term does not say.  That is the whole residue of intgrah's quotient,
where a stage is a morphism and carries its typing.

The conclusion is his `IsDirected` — a common upper bound *in the set* —
rather than `popl27`'s `Compat ∧ join`, which is `DirAt.join`. -/
def DirAt (Γ : List Term) (t : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ ρ}, Adm Δ Γ σ ρ →
    ∀ {{m₁ m₂}}, Interp Δ Γ t σ ρ m₁ → Interp Δ Γ t σ ρ m₂ →
      ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s

/-- Stage invariance: an approximant at one substitution is one at any
definitionally equal substitution, both admissible for the valuation. -/
def StageInv (Γ : List Term) (t : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ σ₂ ρ}, Adm Δ Γ σ ρ → Adm Δ Γ σ₂ ρ → Ctx.SubstEq Δ σ σ₂ Γ →
    ∀ {{m}}, Interp Δ Γ t σ ρ m → Interp Δ Γ t σ₂ ρ m

/-- **The bundle**: directedness across two definitionally equal
substitutions.  Two approximants, one at each, have a common upper bound
that is an approximant at both.  At `σ₂ = σ` this is `DirAt`; with `⊥` as
the second approximant it is `StageInv`; and the two together give it back
(`SoundDir.mk`).

Both substitutions are admissible for the valuation, which is what the
soundness induction's hypotheses speak about. -/
def SoundDir (Γ : List Term) (t : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ σ₂ ρ}, Adm Δ Γ σ ρ → Adm Δ Γ σ₂ ρ → Ctx.SubstEq Δ σ σ₂ Γ →
    ∀ {{m₁ m₂}}, Interp Δ Γ t σ ρ m₁ → Interp Δ Γ t σ₂ ρ m₂ →
      ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ Interp Δ Γ t σ₂ ρ s ∧
        TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s

theorem SoundDir.diag {Γ : List Term} {t} (h : SoundDir Γ t) : DirAt Γ t :=
  fun _ _ _ hAdm _ _ h₁ h₂ =>
    have ⟨s, hws, hs, _, hl₁, hl₂⟩ := h hAdm hAdm hAdm.stage h₁ h₂
    ⟨s, hws, hs, hl₁, hl₂⟩

theorem SoundDir.stage {Γ : List Term} {t} (h : SoundDir Γ t) : StageInv Γ t :=
  fun _ _ _ _ hAdm hAdm₂ W _ hm =>
    have ⟨_, _, _, hs, hl, _⟩ := h hAdm hAdm₂ W hm (Interp.bot (n := 0))
    hs.mono hAdm.ctx hl

theorem SoundDir.mk {Γ : List Term} {t} (hd : DirAt Γ t) (hs : StageInv Γ t) :
    SoundDir Γ t := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m₁ m₂ h₁ h₂
  have ⟨s, hws, hs', hl₁, hl₂⟩ := hd hAdm h₁ (hs hAdm₂ hAdm (W.symm hAdm.ctx) h₂)
  exact ⟨s, hws, hs', hs hAdm hAdm₂ W hs', hl₁, hl₂⟩

/-- Directedness gives compatibility and the join, `popl27`'s form. -/
theorem DirAt.join {Γ : List Term} {t} (h : DirAt Γ t) {Δ σ ρ} (hAdm : Adm Δ Γ σ ρ) {m₁ m₂}
    (h₁ : Interp Δ Γ t σ ρ m₁) (h₂ : Interp Δ Γ t σ ρ m₂) :
    TShape.Compat Δ m₁ m₂ ∧ Interp Δ Γ t σ ρ (m₁.join m₂) :=
  have ⟨_, hws, hs, hle₁, hle₂⟩ := h hAdm h₁ h₂
  ⟨.of_common_upper hAdm.ctx hws hle₁ hle₂, hs.mono hAdm.ctx (TShape.join_le hAdm.ctx hle₁ hle₂)⟩

theorem SoundDir.join {Γ : List Term} {t} (h : SoundDir Γ t) {Δ σ ρ} (hAdm : Adm Δ Γ σ ρ)
    {m₁ m₂} (h₁ : Interp Δ Γ t σ ρ m₁) (h₂ : Interp Δ Γ t σ ρ m₂) :
    TShape.Compat Δ m₁ m₂ ∧ Interp Δ Γ t σ ρ (m₁.join m₂) :=
  h.diag.join hAdm h₁ h₂

/-- Directedness for such a term: `⊥` is its own upper bound. -/
theorem dir_of_bot {Γ : List Term} {t : Term}
    (h : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.2 = .bot) : DirAt Γ t :=
  fun _ _ _ _ _ _ hm₁ hm₂ =>
  ⟨.bot, trivial, .of_bot rfl, TShape.bot_le' (h hm₁), TShape.bot_le' (h hm₂)⟩

/-- Directedness for a variable: its slot bounds everything. -/
theorem dir_bvar {Γ : List Term} {i : Nat} {A : Term} (hlk : Lookup Γ i A) :
    DirAt Γ (.bvar i) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  refine ⟨ρ i, hwρ hlk, .bvar hlk (.refl (hwρ hlk)), ?_, ?_⟩
  · cases h₁ with | bot => exact TShape.bot_le' rfl | bvar _ hle => exact hle
  · cases h₂ with | bot => exact TShape.bot_le' rfl | bvar _ hle => exact hle

/-- Directedness for such a term: the canonical shape bounds everything. -/
theorem dir_atom {Γ : List Term} {t : Term} {s : TShape}
    (hle : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.LE Δ s)
    (hmk : ∀ {Δ Γ' σ ρ m}, m.LE Δ s → Interp Δ Γ' t σ ρ m)
    (hws : ∀ {Δ : List Term}, s.WF Δ) : DirAt Γ t :=
  fun _ _ _ _ _ _ hm₁ hm₂ =>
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

/-! ## Extending an admissible stage -/

/-- A slot named by a typed term extends an admissible stage. -/
theorem Adm.cons_slot {Δ Γ : List Term} {A tm : Term} {u : Bool} {σ ρ x d}
    (hAdm : Adm Δ Γ σ ρ) (hA : Γ ⊢ A : .sort u) (htm : Δ ⊢ tm : A.subst σ)
    (hd : Interp Δ Γ A σ ρ d) (hslot : d.Slot Δ (A.subst σ) tm x) :
    Adm Δ (A :: Γ) (σ.cons tm) (ρ.push x) :=
  .cons hAdm (.cons hAdm.stage hA htm) hAdm.stage.wf hd hslot

/-- The same slot, read at a definitionally equal stage and name. -/
theorem Adm.cons_slot₂ {Δ Γ : List Term} {A tm tm₂ : Term} {u : Bool} {σ σ₂ ρ x d}
    (hAdm₂ : Adm Δ Γ σ₂ ρ) (hA : Γ ⊢ A : .sort u) (W : Ctx.SubstEq Δ σ σ₂ Γ)
    (ihA : StageInv Γ A) (hAdm : Adm Δ Γ σ ρ) (htm : Δ ⊢ tm ≡ tm₂ : A.subst σ)
    (hd : Interp Δ Γ A σ ρ d) (hslot : d.Slot Δ (A.subst σ) tm x) :
    Adm Δ (A :: Γ) (σ₂.cons tm₂) (ρ.push x) := by
  have hΔ := hAdm.ctx
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  exact hAdm₂.cons_slot hA (hAσ.defeqDF htm.hasType.2) (ihA hAdm hAdm₂ W hd)
    ((hslot.defeq hΔ htm).conv (.symm ⟨u, hAσ⟩))

/-- A numeral's predecessor is a slot at `nat`, under any name: what a
`natCase_succ` clause carries. -/
theorem TypedAt.pred_slot {Δ Γ : List Term} {M t : Term} {σ ρ} {n} {v : Shape n}
    (hMty : TypedAt Γ M .nat) (hAdm : Adm Δ Γ σ ρ)
    (hM : Interp Δ Γ M σ ρ (Shape.T (n := n+1) v.succ)) : TShape.Slot Δ .nat .nat t v.T := by
  have hΔ := hAdm.ctx
  obtain ⟨cM, hcM, htyM⟩ := hMty hAdm hM
  have hvnat : v.T.HasType Δ .nat := (htyM.isNumeral hΔ hcM.le_nat).pred.hasType
  exact ⟨.base id hvnat (Shape.WF.numeral_mem (htyM.isNumeral hΔ hcM.le_nat).pred hvnat.wf.1),
    .refl .nat⟩

/-- A predecessor slot extends an admissible stage at `nat`. -/
theorem Adm.cons_pred {Δ Γ : List Term} {t : Term} {σ ρ} {x : TShape}
    (hAdm : Adm Δ Γ σ ρ) (ht : Δ ⊢ t : .nat) (hsl : TShape.Slot Δ .nat .nat t x) :
    Adm Δ (.nat :: Γ) (σ.cons t) (ρ.push x) :=
  .cons hAdm (.cons hAdm.stage .nat ht) hAdm.stage.wf .nat' hsl

/-- So does any approximant of a term typed at `nat`. -/
theorem Adm.cons_nat {Δ Γ : List Term} {M t : Term} {σ ρ} {x : TShape}
    (hAdm : Adm Δ Γ σ ρ) (hMty : TypedAt Γ M .nat)
    (hM : Interp Δ Γ M σ ρ x) (ht : Δ ⊢ t : .nat) :
    Adm Δ (.nat :: Γ) (σ.cons t) (ρ.push x) := by
  obtain ⟨cM, hcM, htyM⟩ := hMty hAdm hM
  have hnum := htyM.isNumeral hAdm.ctx hcM.le_nat
  refine .cons hAdm (.cons hAdm.stage .nat ht) hAdm.stage.wf .nat' ⟨.base id hnum.hasType ?_, .refl .nat⟩
  exact Shape.WF.numeral_mem hnum hnum.hasType.wf.1

/-! ## Stage invariance, former by former

Each former's case of the old `Interp.stage`, now a closure lemma: the
subterms' stage invariance (from their bundles) gives the former's.  The
typing of the term is only inverted for its annotations' typings, which
move its labels. -/

theorem stage_of_bot {Γ : List Term} {t : Term}
    (h : ∀ {Δ Γ' σ ρ m}, Interp Δ Γ' t σ ρ m → m.2 = .bot) : StageInv Γ t :=
  fun _ _ _ _ _ _ _ _ hm => .of_bot (h hm)

theorem stage_bvar {Γ : List Term} {i : Nat} : StageInv Γ (.bvar i) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | bvar hlk hle => exact .bvar hlk hle

theorem stage_sort {Γ : List Term} {u} : StageInv Γ (.sort u) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | sort hle => exact .sort hle

theorem stage_unit {Γ : List Term} {r} : StageInv Γ (.unit r) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | unit hle => exact .unit hle

theorem stage_nat {Γ : List Term} : StageInv Γ .nat := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | nat hle => exact .nat hle

theorem stage_zero {Γ : List Term} : StageInv Γ .zero := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | zero hle => exact .zero hle

theorem stage_refl {Γ : List Term} {r a} : StageInv Γ (.refl r a) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | refl hle => exact .refl hle

theorem stage_succ {Γ : List Term} {N : Term} (ih : StageInv Γ N) : StageInv Γ (.succ N) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | succ hv hle
  exact .succ (ih hAdm hAdm₂ W hv) hle

theorem stage_fst {Γ : List Term} {p : Term} (ih : StageInv Γ p) : StageInv Γ (.fst p) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | fst hp hle
  exact .fst (ih hAdm hAdm₂ W hp) hle

/-- A λ-shape approximating `F` has its label definitionally equal to
`A₀` at the stage.  In the original this is the function's Π-fixedness
and `outputAtom_rawPi_fixed_support`; `IsDefEq.sound` gives it as
`Interp.lam_label_ty` on `SoundTy F (Π A₀ B)`. -/
def PinApp (Γ : List Term) (F A₀ : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ ρ} {n} {A : Term} {g : ShapeFun n}, Adm Δ Γ σ ρ →
    Interp Δ Γ F σ ρ (Shape.T (n := n+1) (ShapeS.lam A g)) → TyEq Δ A (A₀.subst σ)

/-- The Σ twin, for `snd`: a pair shape approximating `p` has its label
definitionally equal to `A₀` at the stage. -/
def PinSnd (Γ : List Term) (p A₀ : Term) : Prop :=
  ∀ {{Δ : List Term}} {σ ρ} {n} {A a₀ : Term} {x y : Shape n}, Adm Δ Γ σ ρ →
    Interp Δ Γ p σ ρ (Shape.T (n := n+1) (ShapeS.pair A a₀ x y)) → TyEq Δ A (A₀.subst σ)

/-- The query moves with the stage at the pair's label, which is
`fst p`'s type there (`PinSnd`). -/
theorem stage_snd {Γ : List Term} {p A₀ : Term} (hpin : PinSnd Γ p A₀)
    (hfst : Γ ⊢ .fst p : A₀) (ih : StageInv Γ p) : StageInv Γ (.snd p) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | snd hp hlab hle
  have heq := (hpin hAdm hp).symm.defeqDF (hfst.subst' hΔ W)
  exact .snd (ih hAdm hAdm₂ W hp) (hlab.trans heq) hle

/-- The query moves with the stage at the λ-shape's label, which is the
argument's type there (`PinApp`). -/
theorem stage_app {Γ : List Term} {F a A₀ : Term} (hpin : PinApp Γ F A₀) (ha : Γ ⊢ a : A₀)
    (ihF : StageInv Γ F) (iha : StageInv Γ a) : StageInv Γ (.app F a) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | app hF hx hev hle
  have heq := (hpin hAdm hF).symm.defeqDF (ha.subst' hΔ W)
  refine .app (ihF hAdm hAdm₂ W hF) (iha hAdm hAdm₂ W hx) ?_ hle heq.hasType.2
  exact hev.mono hΔ ⟨heq.hasType.1.isType hΔ, heq⟩ (.refl hx.wf)

theorem stage_lam {Γ : List Term} {A b T : Term} (hAnn : Γ ⊢ .lam A b : T)
    (ihA : StageInv Γ A) (ihb : StageInv (A :: Γ) b) : StageInv Γ (.lam A b) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  obtain ⟨⟨u, hA⟩, _⟩ := hAnn.lam_regular (.inl rfl)
  have hAσ : TyEq Δ (A.subst σ) (A.subst σ₂) := ⟨u, hA.subst' hΔ W⟩
  cases H with | bot => exact .bot | @lam _ _ _ _ _ _ _ _ _ hAint hdty hc hwf hNV hbody hle _
  refine .lam (ihA hAdm hAdm₂ W hAint) hdty (hc.conv hAσ.symm) ⟨hwf.1, hwf.2.1, hwf.2.2.1.retype hAσ, hAσ.refl_r⟩ hNV
    (fun e he => ?_) ?_ ⟨u, hA⟩
  · have hwe := hwf.2.2.1.1 e he
    have W' : Ctx.SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
    have hsl := (⟨hNV e he, hc⟩ : TShape.Slot ..)
    exact ihb (hAdm.cons_slot hA hwe.2.1 hAint hsl)
      (hAdm₂.cons_slot₂ hA W ihA hAdm hwe.2.1 hAint hsl) W' (hbody e he)
  exact hle.trans hΔ (TShape.LE.T.2 ⟨.refl hwf.2.2.1, hwf.1, hwf.2.1, hAσ, hwf.2.2.2⟩)

theorem stage_forallE {Γ : List Term} {A B T : Term} (hAnn : Γ ⊢ .forallE A B : T)
    (ihA : StageInv Γ A) (ihB : StageInv (A :: Γ) B) : StageInv Γ (.forallE A B) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.forallE_regular (.inl rfl)
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  have hBσ : A.subst σ :: Δ ⊢ B.subst σ.lift ≡ B.subst σ₂.lift : .sort v :=
    hB.subst' (Γ₀ := A.subst σ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hA hAσ.hasType.1)
  cases H with | bot => exact .bot | forallE hAint hdty hwf hNV hbody hle
  refine .forallE (ihA hAdm hAdm₂ W hAint) hdty ?_ hNV (fun e he => ?_) ?_ ⟨u, hA⟩ ⟨v, hB⟩
  · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.defeqDF_l hΔ hBσ).hasType.2⟩, ?_, ?_, trivial⟩
    · exact hwf.2.2.1.conv ⟨u, hAσ.symm⟩
    refine (hwf.2.2.2.1.forget.retype ⟨u, hAσ⟩).name fun e he => ?_
    refine (hwf.2.2.2.1.canon e he).conv ⟨v, ?_⟩
    exact hAσ.hasType.2.instDF hΔ .sort (hAσ.defeqDF_l hΔ hBσ).symm
      (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
  · have hwe := hwf.2.2.2.1.1 e he
    have W' : Ctx.SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
    have hsl := (⟨hNV e he, hwf.2.2.1⟩ : TShape.Slot ..)
    exact ihB (hAdm.cons_slot hA hwe.2.1 hAint hsl)
      (hAdm₂.cons_slot₂ hA W ihA hAdm hwe.2.1 hAint hsl) W' (hbody e he)
  exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨⟨u, hAσ⟩, v, hBσ⟩, .refl hwf.2.2.1.forget,
    .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)

theorem stage_sigma {Γ : List Term} {A B T : Term} (hAnn : Γ ⊢ .sigma A B : T)
    (ihA : StageInv Γ A) (ihB : StageInv (A :: Γ) B) : StageInv Γ (.sigma A B) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  obtain ⟨⟨u, hA⟩, v, hB⟩ := hAnn.sigma_regular (.inl rfl)
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  have hBσ : A.subst σ :: Δ ⊢ B.subst σ.lift ≡ B.subst σ₂.lift : .sort v :=
    hB.subst' (Γ₀ := A.subst σ :: Δ) ⟨hΔ, _, hAσ.hasType.1⟩ (W.lift hA hAσ.hasType.1)
  cases H with | bot => exact .bot | sigma hAint hdty hwf hNV hbody hle
  refine .sigma (ihA hAdm hAdm₂ W hAint) hdty ?_ hNV (fun e he => ?_) ?_ ⟨u, hA⟩ ⟨v, hB⟩
  · refine ⟨⟨u, hAσ.hasType.2⟩, ⟨v, (hAσ.defeqDF_l hΔ hBσ).hasType.2⟩, ?_, ?_, trivial⟩
    · exact hwf.2.2.1.conv ⟨u, hAσ.symm⟩
    refine (hwf.2.2.2.1.forget.retype ⟨u, hAσ⟩).name fun e he => ?_
    refine (hwf.2.2.2.1.canon e he).conv ⟨v, ?_⟩
    exact hAσ.hasType.2.instDF hΔ .sort (hAσ.defeqDF_l hΔ hBσ).symm
      (hAσ.defeqDF (hwf.2.2.2.1.1 e he).2.1)
  · have hwe := hwf.2.2.2.1.1 e he
    have W' : Ctx.SubstEq Δ (σ.cons e.tm) (σ₂.cons e.tm) (A :: Γ) := .cons W hA hwe.2.1
    have hsl := (⟨hNV e he, hwf.2.2.1⟩ : TShape.Slot ..)
    exact ihB (hAdm.cons_slot hA hwe.2.1 hAint hsl)
      (hAdm₂.cons_slot₂ hA W ihA hAdm hwe.2.1 hAint hsl) W' (hbody e he)
  exact hle.trans hΔ (TShape.LE.T.2 ⟨⟨⟨u, hAσ⟩, v, hBσ⟩, .refl hwf.2.2.1.forget,
    .refl hwf.2.2.2.1.forget, hwf.2.2.1, hwf.2.2.2.1.canon⟩)

theorem stage_pair {Γ : List Term} {A B a b T : Term} (hAnn : Γ ⊢ .pair A B a b : T)
    (ihA : StageInv Γ A) (ihB : StageInv (A :: Γ) B) (iha : StageInv Γ a)
    (ihb : StageInv Γ b) : StageInv Γ (.pair A B a b) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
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
  exact .pair (iha hAdm hAdm₂ W hainp) (ihb hAdm hAdm₂ W hbout) (ihA hAdm hAdm₂ W hAint) hdty
    ((hslot.defeq hΔ haσ).conv hAσ.symm) hwf'
    (ihB (hAdm.cons_slot hA (hat.subst hΔ hAdm.stage) hAint hslot)
      (hAdm₂.cons_slot₂ hA W ihA hAdm haσ hAint hslot) W' hcode) hcty
    (hle.trans hΔ (TShape.LE.T.2 hle'₀)) ⟨u, hA⟩ hat

theorem stage_natCase {Γ : List Term} {C M a b T : Term} (hAnn : Γ ⊢ .natCase C M a b : T)
    (ihM : StageInv Γ M) (iha : StageInv Γ a) (ihb : StageInv (.nat :: Γ) b) :
    StageInv Γ (.natCase C M a b) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  obtain ⟨hMt, _⟩ := hAnn.natCase_regular (.inl rfl)
  have hMσ : Δ ⊢ M.subst σ ≡ M.subst σ₂ : .nat := hMt.subst' hΔ W
  cases H with
  | bot => exact .bot
  | natCase_zero hM hz ha =>
    exact .natCase_zero (ihM hAdm hAdm₂ W hM) (hMσ.symm.trans hz) (iha hAdm hAdm₂ W ha) hMt
  | @natCase_succ _ _ _ _ _ _ _ _ _ v _ hM heq hsl hbody
  refine .natCase_succ (ihM hAdm hAdm₂ W hM) (hMσ.symm.trans heq) hsl ?_ hMt
  have W' : Ctx.SubstEq Δ (σ.cons _) (σ₂.cons _) (.nat :: Γ) :=
    .cons W .nat (heq.succ_regular (.inr rfl))
  have ht := heq.succ_regular (.inr rfl)
  exact ihb (hAdm.cons_pred ht hsl) (hAdm₂.cons_pred ht hsl) W' hbody

/-- The tower is not structural in the term, so this one runs on the
derivation: each level's self-premise is the level below. -/
theorem stage_Y {Γ : List Term} {A b T : Term} (hAnn : Γ ⊢ .Y A b : T)
    (ihA : StageInv Γ A) (ihb : StageInv (A :: Γ) b) : StageInv Γ (.Y A b) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  obtain ⟨⟨u, hA⟩, hYt, _⟩ := hAnn.Y_regular (.inl rfl)
  suffices key : ∀ {Γ₂ t' σ' ρ' m}, Interp Δ Γ₂ t' σ' ρ' m → ∀ {σ₃}, t' = .Y A b → Γ₂ = Γ →
      Adm Δ Γ₂ σ' ρ' → Adm Δ Γ₂ σ₃ ρ' → Ctx.SubstEq Δ σ' σ₃ Γ₂ →
      Interp Δ Γ₂ (.Y A b) σ₃ ρ' m from
    key H rfl rfl hAdm hAdm₂ W
  intro Γ₂ t' σ' ρ' m H σ₃ ht' hΓ₂ hA₁ hA₂ W₂
  induction H generalizing σ₃ with
  | bot => exact .bot
  | @Y Γ₂ σ' ρ' m A₂ b₂ x d hx hAd hdty hslot hbody _ _ ihx => ?_
  | _ => simp at ht'
  cases ht'; subst hΓ₂
  have hYσ : Δ ⊢ (Term.Y A b).subst σ' ≡ (Term.Y A b).subst σ₃ : A.subst σ' :=
    hYt.subst' hΔ W₂
  have W' : Ctx.SubstEq Δ (σ'.cons ((Term.Y A b).subst σ'))
      (σ₃.cons ((Term.Y A b).subst σ₃)) (A :: Γ₂) := .cons W₂ hA hYσ
  refine .Y (ihx rfl rfl hA₁ hA₂ W₂) (ihA hA₁ hA₂ W₂ hAd) hdty ?_
    (ihb (hA₁.cons_slot hA hYσ.hasType.1 hAd hslot) (hA₂.cons_slot₂ hA W₂ ihA hA₁ hYσ hAd hslot)
      W' hbody) ⟨u, hA⟩ hYt
  exact (hslot.defeq hΔ hYσ).conv (.symm ⟨u, hA.subst' hΔ W₂⟩)

theorem stage_id {Γ : List Term} {r u : Bool} {A a b : Term} (hA : Γ ⊢ A : .sort u)
    (hat : Γ ⊢ a : A) (hbt : Γ ⊢ b : A) : StageInv Γ (.id r A a b) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  cases H with | bot => exact .bot | id hle
  refine .id (hle.trans hΔ (TShape.LE.T.2 ?_)) ⟨u, hA⟩ hat hbt
  exact ⟨rfl, ⟨u, hA.subst' hΔ W⟩, hat.subst' hΔ W, hbt.subst' hΔ W⟩

theorem stage_tr {Γ : List Term} {r : Bool} {A a b C X Hp T : Term} (hAnn : Γ ⊢ .tr r A a b C X Hp : T)
    (ihA : StageInv Γ A) (iha : StageInv Γ a) (ihb : StageInv Γ b)
    (ihC : StageInv (A :: Γ) C) (ihX : StageInv Γ X) : StageInv Γ (.tr r A a b C X Hp) := by
  intro Δ σ σ₂ ρ hAdm hAdm₂ W m H
  have hΔ := hAdm.ctx
  obtain ⟨⟨u, hA⟩, hat, hbt, hht, ⟨a₀, C₀, v₀, hx₀, ha₀, hC₀⟩, _⟩ := hAnn.tr_regular (.inl rfl)
  have hbσ : Δ ⊢ b.subst σ ≡ b.subst σ₂ : A.subst σ := hbt.subst' hΔ W
  have haσ : Δ ⊢ a.subst σ ≡ a.subst σ₂ : A.subst σ := hat.subst' hΔ W
  have WC : Ctx.SubstEq Δ (σ.cons (b.subst σ)) (σ₂.cons (b.subst σ₂)) (A :: Γ) :=
    .cons W hA hbσ
  cases H with | bot => exact .bot | tr hle hX ha hb hAint hslotv hC hcb hslotc hH heq
  have hAσ : Δ ⊢ A.subst σ ≡ A.subst σ₂ : .sort u := hA.subst' hΔ W
  refine .tr hle (ihX hAdm hAdm₂ W hX) (iha hAdm hAdm₂ W ha) (ihb hAdm hAdm₂ W hb) (ihA hAdm hAdm₂ W hAint) ?_
    (ihC (hAdm.cons_slot hA (hbt.subst hΔ hAdm.stage) hAint hslotv)
      (hAdm₂.cons_slot₂ hA W ihA hAdm hbσ hAint hslotv) WC hC) hcb ?_ (fun hr => ?_) ?_ ⟨u, hA⟩ hat hbt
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
theorem graph_cross {Γ Δ : List Term} {A t : Term} {σ ρ} {u : Bool}
    (hAdm : Adm Δ Γ σ ρ) (hAty : Γ ⊢ A : .sort u)
    {d : TShape} (hd : Interp Δ Γ A σ ρ d) (hdc : d.WF Δ (A.subst σ))
    (hdir : SoundDir (A :: Γ) t)
    {n₁ n₂ k} (k₁ : n₁ ≤ k) (k₂ : n₂ ≤ k) {f₁ : ShapeFun n₁} {f₂ : ShapeFun n₂}
    (hent₁ : ∀ e ∈ f₁, Shape.WF Δ e.inp) (hent₂ : ∀ e ∈ f₂, Shape.WF Δ e.inp)
    (hnm₁ : ∀ e ∈ f₁, d.Named Δ e.inp.T e.tm) (hnm₂ : ∀ e ∈ f₂, d.Named Δ e.inp.T e.tm)
    (hbody₁ : ∀ e ∈ f₁, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    (hbody₂ : ∀ e ∈ f₂, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T) :
    ShapeFun.Compat Shape.Compat Δ (A.subst σ)
      (ShapeFun.lift (Shape.lift k) f₁) (ShapeFun.lift (Shape.lift k) f₂) := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ Γ := hAdm.wf
  intro e he e' he' hlab hin
  obtain ⟨a, ha, rfl⟩ := ShapeFun.mem_lift.1 he
  obtain ⟨b, hb, rfl⟩ := ShapeFun.mem_lift.1 he'
  -- the two inputs, read at the common level, and their join
  have hwx₁ : TShape.WF Δ (Shape.T (a.inp.lift k)) := (Shape.lift_wf k₁).2 (hent₁ a ha)
  have hwx₂ : TShape.WF Δ (Shape.T (b.inp.lift k)) := (Shape.lift_wf k₂).2 (hent₂ b hb)
  have hcx : TShape.Compat Δ (Shape.T (a.inp.lift k)) (b.inp.lift k).T :=
    TShape.Compat.T.2 hin
  have ⟨hjx₁, hjx₂⟩ := TShape.le_join hΔ hwx₁ hwx₂ hcx
  -- the joined input is a slot named by both labels, so both extended
  -- stages are admissible
  have hab : Δ ⊢ a.tm ≡ b.tm : A.subst σ := hlab.2
  have hnj : d.Named Δ ((Shape.T (a.inp.lift k)).join (b.inp.lift k).T) a.tm :=
    ((hnm₁ a ha).lift_subject hΔ k₁).join hΔ hcx
      (((hnm₂ b hb).lift_subject hΔ k₂).defeq hΔ hdc hab.symm)
  have hAa := hAdm.cons_slot hAty hab.hasType.1 hd ⟨hnj, hdc⟩
  have hAb := hAdm.cons_slot hAty hab.hasType.2 hd ⟨hnj.defeq hΔ hdc hab, hdc⟩
  -- the label equation relates the two bodies' substitutions, and the
  -- bundle bounds them across it
  have Wab : Ctx.SubstEq Δ (σ.cons a.tm) (σ.cons b.tm) (A :: Γ) := .cons W hAty hab
  have hB₁ := (hbody₁ a ha).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ,
    (TShape.LE.le_lift hΔ (m := a.inp.T) k₁ (hent₁ a ha)).trans hΔ hjx₁⟩)
  have hB₂ := (hbody₂ b hb).mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ,
    (TShape.LE.le_lift hΔ (m := b.inp.T) k₂ (hent₂ b hb)).trans hΔ hjx₂⟩)
  obtain ⟨_, _, _, _, hs₁, hs₂⟩ := hdir hAa hAb Wab hB₁ hB₂
  exact (TShape.Compat.def k₁ k₂).1 (.of_common_upper hΔ (by assumption) hs₁ hs₂)

/-- **The lookup combinator.**  Looking a query up in a graph whose entries
are approximants of one body family `u ↦ ⟦t⟧(σ.cons u)` gives an
approximant of the family at the query, under the same hypothesis as
`graph_cross`: an entry is moved to the query along its label equation by
the bundle's stage invariance, and the lookup's joins are bounded by its
directedness.  The input is a slot named by the query, which is what makes
both extended stages admissible. -/
theorem graph_lookup {Γ Δ : List Term} {A t : Term} {σ ρ} {u : Bool}
    (hAdm : Adm Δ Γ σ ρ) (hAty : Γ ⊢ A : .sort u)
    {d : TShape} (hd : Interp Δ Γ A σ ρ d) (hdc : d.WF Δ (A.subst σ))
    (hdir : SoundDir (A :: Γ) t) {n} {g : ShapeFun n}
    (hbody : ∀ e ∈ g, Interp Δ (A :: Γ) t (σ.cons e.tm) (ρ.push e.inp.T) e.out.T)
    {ty tm : Term} {x : TShape} (hxn : d.Named Δ x tm)
    (hq : Δ ⊢ tm : ty) (hty : TyEq Δ ty (A.subst σ)) {c : TShape}
    (hc : TEvaluates Δ g ty tm x c) :
    Interp Δ (A :: Γ) t (σ.cons tm) (ρ.push x) c := by
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ Γ := hAdm.wf
  have htm : Δ ⊢ tm : A.subst σ := hty.defeqDF hq
  have hAtm := hAdm.cons_slot hAty htm hd ⟨hxn, hdc⟩
  induction hc with
  | bot => exact .bot
  | @entry ej hej hlabj hin =>
    obtain ⟨_, htmj⟩ := hlabj
    have hj : Δ ⊢ ej.tm ≡ tm : A.subst σ := hty.defeqDF htmj
    have hAj := hAdm.cons_slot hAty hj.hasType.1 hd ⟨hxn.defeq hΔ hdc hj.symm, hdc⟩
    exact hdir.stage hAj hAtm (.cons W hAty hj) ((hbody ej hej).mono_val hΔ
      (Valuation.LE.push.2 ⟨.refl hwρ, hin⟩))
  | lower hle' _ ih => exact ih.mono hΔ hle'
  | join _ _ _ ih₁ ih₂ => exact (hdir.join hAtm ih₁ ih₂).2

/-- Directedness of a Π-type's interpretation: the `forallEDF` case of
`Sound.dir`. -/
theorem sound_forallE_dir {Γ : List Term} {A B : Term} {u v : Bool}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u) (hB : A :: Γ ⊢ B ≡ B : .sort v)
    (ihAdir : DirAt Γ A) (ihBdir : SoundDir (A :: Γ) B) :
    DirAt Γ (.forallE A B) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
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
  have ⟨hcd, hdj⟩ := ihAdir.join hAdm hA₁ hA₂
  have hcd' : (d₁.lift (max n₁ n₂)).Compat Δ (d₂.lift (max n₁ n₂)) :=
    (TShape.Compat.def k₁ k₂).1 hcd
  have hwd₁ : d₁.WF Δ := hwf₁.2.2.1.forget
  have hwd₂ : d₂.WF Δ := hwf₂.2.2.1.forget
  have hwl₁ := (Shape.lift_wf k₁).2 hwd₁
  have hwl₂ := (Shape.lift_wf k₂).2 hwd₂
  have hwdj : ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).WF Δ := hwl₁.join hΔ hcd' hwl₂
  have hdj' : Interp Δ Γ A σ ρ
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T := hdj
  have hdjc : Shape.WF Δ ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))) (A.subst σ) :=
    ((Shape.lift_wf k₁).2 hwf₁.2.2.1).join_mem hΔ hcd' ((Shape.lift_wf k₂).2 hwf₂.2.2.1)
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
    graph_cross hAdm hAty hdj' hdjc ihBdir
      k₁ k₂ (fun e he => (hwf₁.2.2.2.1.1 e he).2.2.1) (fun e he => (hwf₂.2.2.2.1.1 e he).2.2.1)
      hdomj₁ hdomj₂ hbody₁ hbody₂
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
`Sound.dir`.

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
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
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
  have ⟨hcd, hdj⟩ := ihAdir.join hAdm hA₁ hA₂
  have hcd' : (d₁.lift (max n₁ n₂)).Compat Δ (d₂.lift (max n₁ n₂)) :=
    (TShape.Compat.def k₁ k₂).1 hcd
  have hwd₁ : d₁.WF Δ := hwf₁.2.2.1.forget
  have hwd₂ : d₂.WF Δ := hwf₂.2.2.1.forget
  have hwl₁ := (Shape.lift_wf k₁).2 hwd₁
  have hwl₂ := (Shape.lift_wf k₂).2 hwd₂
  have hwdj : ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).WF Δ := hwl₁.join hΔ hcd' hwl₂
  have hdj' : Interp Δ Γ A σ ρ
      ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))).T := hdj
  have hdjc : Shape.WF Δ ((d₁.lift (max n₁ n₂)).join (d₂.lift (max n₁ n₂))) (A.subst σ) :=
    ((Shape.lift_wf k₁).2 hwf₁.2.2.1).join_mem hΔ hcd' ((Shape.lift_wf k₂).2 hwf₂.2.2.1)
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
    graph_cross hAdm hAty hdj' hdjc ihBdir
      k₁ k₂ (fun e he => (hwf₁.2.2.2.1.1 e he).2.2.1) (fun e he => (hwf₂.2.2.2.1.1 e he).2.2.1)
      hdomj₁ hdomj₂ hbody₁ hbody₂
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

/-- Directedness of a λ: the `lamDF` case of `Sound.dir`.

The upper bound of two λ-shapes has one label (both come from the same
term at the same stage) and the graphs appended. -/
theorem sound_lam_dir {Γ : List Term} {A b : Term} {u : Bool}
    (hΓ : ⊢ Γ) (hAty : Γ ⊢ A : .sort u)
    (ihAdir : DirAt Γ A) (ihbdir : SoundDir (A :: Γ) b) :
    DirAt Γ (.lam A b) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @lam _ _ _ _ n₁ g₁ d₁ _ _ hA₁ hd₁ hc₁ hwf₁ hNV₁ hbody₁ hle₁ hAt
  cases h₂ with
  | bot =>
    refine ⟨_, TShape.WF.T.2 hwf₁, ?_, hle₁, TShape.bot_le' rfl⟩
    exact .lam hA₁ hd₁ hc₁ hwf₁ hNV₁ hbody₁ (.refl hwf₁) hAt
  | @lam _ _ _ _ n₂ g₂ d₂ _ _ hA₂ hd₂ hc₂ hwf₂ hNV₂ hbody₂ hle₂
  have hΓA : ⊢ (A :: Γ) := ⟨hΓ, _, hAty⟩
  have k₁ : n₁ ≤ max n₁ n₂ := Nat.le_max_left ..
  have k₂ : n₂ ≤ max n₁ n₂ := Nat.le_max_right ..
  -- the joined domain shape, from `A`'s own directedness
  have ⟨hcd, hdj⟩ := ihAdir.join hAdm hA₁ hA₂
  have hdjty : (d₁.join d₂).HasType Δ .type :=
    hd₁.join_sort' hΔ rfl hd₂ hcd
  have hdjc : (d₁.join d₂).WF Δ (A.subst σ) := hc₁.join hΔ hcd hc₂
  have ⟨hled₁, hled₂⟩ := TShape.le_join hΔ hA₁.wf hA₂.wf hcd
  have hdomj₁ e (he : e ∈ g₁) : (d₁.join d₂).Named Δ e.inp.T e.tm :=
    (hNV₁ e he).mono_r hΔ hled₁ hdjty
  have hdomj₂ e (he : e ∈ g₂) : (d₁.join d₂).Named Δ e.inp.T e.tm :=
    (hNV₂ e he).mono_r hΔ hled₂ hdjty
  -- **the cross pairs**
  have hcross : ShapeFun.Compat Shape.Compat Δ (A.subst σ)
      (ShapeFun.lift (.lift (max n₁ n₂)) g₁)
      (ShapeFun.lift (.lift (max n₁ n₂)) g₂) :=
    graph_cross hAdm hAty hdj hdjc ihbdir
      k₁ k₂ (fun e he => (hwf₁.2.2.1.1 e he).2.2.1) (fun e he => (hwf₂.2.2.1.1 e he).2.2.1)
      hdomj₁ hdomj₂ hbody₁ hbody₂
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
  refine .lam hdj hdjty hdjc hwSJ ?_ ?_ (.refl hwSJ) ⟨u, hAty⟩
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

/-- Directedness of a pair: the `pairDF` case of `Sound.dir`.

The upper bound has the components joined by their own directedness, the
name shared (the clause reads it off the term), and the codomain code
joined by the body's.  With the graph gone this is shorter than the λ
case: there are no entries to merge and no stage to move. -/
theorem dir_pair {Γ : List Term} {A B a b : Term}
    (ihA : DirAt Γ A) (ihB : DirAt (A :: Γ) B)
    (iha : DirAt Γ a) (ihb : DirAt Γ b) :
    DirAt Γ (.pair A B a b) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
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
  obtain ⟨hcx, hjx⟩ := iha.join hAdm ha₁ ha₂
  obtain ⟨hcy, hjy⟩ := ihb.join hAdm hb₁ hb₂
  obtain ⟨hcd, hjd⟩ := ihA.join hAdm hA₁ hA₂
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
  -- the joined first component is a slot named by `a[σ]` at the joined
  -- domain, so the extended stage is admissible
  have hnj : (d₁.join d₂).Named Δ ((Shape.T x₁).join (Shape.T x₂)) (a.subst σ) :=
    (hslot₁.1.mono_r hΔ hled₁ hdjty).join hΔ hcx (hslot₂.1.mono_r hΔ hled₂ hdjty)
  have hAdm' : Adm Δ (A :: Γ) (σ.cons (a.subst σ)) (ρ.push ((Shape.T x₁).join (Shape.T x₂))) := by
    obtain ⟨_, hAt⟩ := hAt
    exact hAdm.cons_slot hAt (hat.subst hΔ W) hjd ⟨hnj, hslot₁.2.join hΔ hcd hslot₂.2⟩
  obtain ⟨hcc, hjc⟩ := ihB.join hAdm' hcode₁' hcode₂'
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

/-- Directedness for `.app`: the `appDF` case of `Sound.dir`. -/
theorem dir_app {Γ : List Term} {F a : Term}
    (ihF : DirAt Γ F) (iha : DirAt Γ a) : DirAt Γ (.app F a) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | app hF₁ ha₁ hev₁ hle₁ hty₁
  cases h₂ with
  | bot =>
    exact ⟨_, hle₁.wf, .app hF₁ ha₁ hev₁ hle₁ hty₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | app hF₂ ha₂ hev₂ hle₂
  -- one λ-shape above both, and one shape above both arguments
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihF hAdm hF₁ hF₂
  obtain ⟨k, A, g, rfl⟩ := hz₁.lam_ub
  obtain ⟨x, hwx, hx, hx₁, hx₂⟩ := iha hAdm ha₁ ha₂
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
  exact .app hz hx (.join hc hev₁' hev₂') (.refl hwy) (hz₁.lam_dom.defeqDF hty₁)

/-- Above a pair shape there is only a pair shape. -/
theorem TShape.LE.pair_ub {Δ : List Term} {n} {A a : Term} {x y : Shape n}
    {z : TShape} (h : (Shape.T (n := n+1) (.pair A a x y)).LE Δ z) :
    ∃ (k : Nat) (A' a' : Term) (x' y' : Shape k),
      z = Shape.T (n := k+1) (.pair A' a' x' y') := by
  obtain ⟨j, t⟩ := z
  obtain ⟨M, _, _, h2⟩ := h.src_succ
  cases j with | zero => cases t <;> cases h2 | succ j
  cases t with | pair A' a' x' y' => exact ⟨j, A', a', x', y', rfl⟩ | _ => cases h2

/-- Directedness for `.fst`: the first component of the argument's own
upper bound, which is a pair shape because it is above one. -/
theorem dir_fst {Γ : List Term} {p : Term} (h : DirAt Γ p) : DirAt Γ (.fst p) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | fst hp₁ hle₁
  cases h₂ with
  | bot => exact ⟨_, hle₁.wf, .fst hp₁ hle₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | fst hp₂ hle₂
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := h hAdm hp₁ hp₂
  obtain ⟨k, A', a', x', y', rfl⟩ := hz₁.pair_ub
  obtain ⟨_, _, hx₁, _⟩ := hz₁.pair_decomp hΔ
  obtain ⟨_, _, hx₂, _⟩ := hz₂.pair_decomp hΔ
  have hwx : TShape.WF Δ (Shape.T x') := TShape.WF.T.2 hwz.2.2.2.1
  exact ⟨x'.T, hwx, .fst hz (.refl hwx), hle₁.trans hΔ hx₁, hle₂.trans hΔ hx₂⟩

/-- Directedness for `.snd`: with the second component unconditional
this is `dir_fst`'s twin — the upper bound's own second component, with
the name moved to it by the order. -/
theorem dir_snd {Γ : List Term} {p : Term} (h : DirAt Γ p) : DirAt Γ (.snd p) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | snd hp₁ hlab₁ hle₁
  cases h₂ with
  | bot =>
    exact ⟨_, hle₁.wf, .snd hp₁ hlab₁ hle₁, .refl hle₁.wf, TShape.bot_le' rfl⟩
  | snd hp₂ hlab₂ hle₂
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := h hAdm hp₁ hp₂
  obtain ⟨k, A', a', x', y', rfl⟩ := hz₁.pair_ub
  obtain ⟨hA₁, ha₁, _, hy₁⟩ := hz₁.pair_decomp hΔ
  obtain ⟨_, _, _, hy₂⟩ := hz₂.pair_decomp hΔ
  have hwy : TShape.WF Δ (Shape.T y') := TShape.WF.T.2 hwz.2.2.2.2
  refine ⟨y'.T, hwy, ?_, hle₁.trans hΔ hy₁, hle₂.trans hΔ hy₂⟩
  exact .snd hz (hA₁.defeqDF (ha₁.symm.trans hlab₁)) (.refl hwy)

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
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hw : (Shape.T (n := 1) (.id r (A.subst σ) (a.subst σ) (b.subst σ))).WF Δ :=
    .id_of hΔ W hA ha hb
  refine ⟨_, hw, .id (.refl hw) ⟨u, hA⟩ ha hb, ?_, ?_⟩
  · cases h₁ with | bot => exact TShape.bot_le' rfl | id hle => exact hle
  · cases h₂ with | bot => exact TShape.bot_le' rfl | id hle => exact hle

/-- Directedness for `.succ`: intgrah's `succ_isDirected`. -/
theorem dir_succ {Γ : List Term} {N : Term} (h : DirAt Γ N) : DirAt Γ (.succ N) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | succ hv₁ hle₁
  cases h₂ with
  | bot =>
    refine ⟨_, ?_, ?_, hle₁, TShape.bot_le' rfl⟩
    · exact hv₁.wf
    · exact .succ hv₁ (.refl hv₁.wf)
  | succ hv₂ hle₂
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := h hAdm hv₁ hv₂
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
    (hMty : TypedAt Γ M .nat) (ihM : DirAt Γ M) (iha : DirAt Γ a) (ihb : SoundDir (.nat :: Γ) b) :
    DirAt Γ (.natCase C M a b) := by
  have hΓN : ⊢ (.nat :: Γ) := ⟨hΓ, _, .nat⟩
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | natCase_zero hM₁ hz₁ ha₁ hMt =>
    cases h₂ with
    | bot => exact ⟨_, ha₁.wf, .natCase_zero hM₁ hz₁ ha₁ hMt, .refl ha₁.wf, TShape.bot_le' rfl⟩
    | natCase_zero _ _ ha₂ =>
      obtain ⟨s, hws, hs, hs₁, hs₂⟩ := iha hAdm ha₁ ha₂
      exact ⟨s, hws, .natCase_zero hM₁ hz₁ hs hMt, hs₁, hs₂⟩
    | natCase_succ hM₂ =>
      obtain ⟨_, hwz, _, hz₁, hz₂⟩ := ihM hAdm hM₁ hM₂
      cases hz₁.zero_succ_absurd hz₂
  | @natCase_succ _ _ _ _ _ _ _ _ n₁ v₁ t₁ hM₁ heq₁ hsl₁ hbody₁ hMt
  cases h₂ with
  | bot =>
    refine ⟨_, hbody₁.wf, ?_, .refl hbody₁.wf, TShape.bot_le' rfl⟩
    exact .natCase_succ hM₁ heq₁ hsl₁ hbody₁ hMt
  | natCase_zero hM₂ =>
    obtain ⟨_, hwz, _, hz₁, hz₂⟩ := ihM hAdm hM₁ hM₂
    cases hz₂.zero_succ_absurd hz₁
  | @natCase_succ _ _ _ _ _ _ _ _ n₂ v₂ t₂ hM₂ heq₂ _ hbody₂
  -- one `succ`-shape above both, so one slot above both predecessors
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihM hAdm hM₁ hM₂
  obtain ⟨k, w, rfl⟩ := hz₁.succ_ub
  have hv₁ := hz₁.succ_decomp hΔ
  have hv₂ := hz₂.succ_decomp hΔ
  -- the two label terms are one, by `succ` injectivity
  have ht : Δ ⊢ t₂ ≡ t₁ : .nat := (heq₁.symm.trans heq₂).symm.succ_inj hΔ
  have Wcons : Ctx.SubstEq Δ (σ.cons t₂) (σ.cons t₁) (.nat :: Γ) := .cons W .nat ht
  -- both bodies at that one slot, and bounded across the label equation
  have hB₁ := hbody₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hv₁⟩)
  have hB₂ := hbody₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hv₂⟩)
  obtain ⟨s, hws, _, hs, hs₂, hs₁⟩ := ihb (hAdm.cons_pred ht.hasType.1 (hMty.pred_slot hAdm hz))
    (hAdm.cons_pred ht.hasType.2 (hMty.pred_slot hAdm hz)) Wcons hB₂ hB₁
  exact ⟨s, hws, .natCase_succ hz heq₁ (hMty.pred_slot hAdm hz) hs hMt, hs₁, hs₂⟩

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
theorem dir_Y_aux {Δ : List Term} {Γ : List Term} {t : Term} {σ ρ} {m₁ : TShape}
    (h₁ : Interp Δ Γ t σ ρ m₁) {A b : Term} (ht : t = .Y A b) (hAdm : Adm Δ Γ σ ρ)
    (ihA : DirAt Γ A) (ihb : DirAt (A :: Γ) b) {m₂} (h₂ : Interp Δ Γ t σ ρ m₂) :
    ∃ s, TShape.WF Δ s ∧ Interp Δ Γ t σ ρ s ∧ TShape.LE Δ m₁ s ∧ TShape.LE Δ m₂ s := by
  induction h₁ generalizing m₂ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, .refl h₂.wf⟩
  | @Y _ _ _ _ _ _ _ _ hx₁ hA₁ hdty₁ hslotY₁ hbody₁ hAt hYt ihx₁ ihA₁ => ?_
  | _ => cases ht
  cases ht
  have hΔ := hAdm.ctx
  have hwρ := hAdm.wf
  cases h₂ with
  | bot =>
    refine ⟨_, hbody₁.wf, ?_, .refl hbody₁.wf, TShape.bot_le' rfl⟩
    exact .Y hx₁ hA₁ hdty₁ hslotY₁ hbody₁ hAt hYt
  | @Y _ _ _ _ _ _ x₂ d₂ hx₂ hA₂ hdty₂ hslotY₂ hbody₂
  -- one tower above both, by the first derivation's own induction
  obtain ⟨z, hwz, hz, hz₁, hz₂⟩ := ihx₁ rfl hAdm ihA ihb hx₂
  -- the slot is their *join*: it is below that bound, so it is an
  -- approximant too, and `Named` is closed under the join — which the
  -- clause needs, since `Adm` reads the slot hereditarily
  have hcj := TShape.Compat.of_common_upper hΔ hwz hz₁ hz₂
  have hwj := TShape.WF.join hΔ hcj hx₁.wf hx₂.wf
  have hjx := Interp.mono hΔ (TShape.join_le hΔ hz₁ hz₂) hz
  -- and their *codes* join too, by the annotation's own directedness
  obtain ⟨dc, hwdc, hdc, hdc₁, hdc₂⟩ := ihA hAdm hA₁ hA₂
  have hcd := TShape.Compat.of_common_upper hΔ hwdc hdc₁ hdc₂
  have hdcty := TShape.HasType.join_sort' hΔ rfl hdty₁ hdty₂ hcd
  have hdcI := Interp.mono hΔ (TShape.join_le hΔ hdc₁ hdc₂) hdc
  obtain ⟨c₁, c₂⟩ := TShape.le_join hΔ hdty₁.wf.1 hdty₂.wf.1 hcd
  have hjd := (hslotY₁.1.mono_r hΔ c₁ hdcty).join hΔ hcj (hslotY₂.1.mono_r hΔ c₂ hdcty)
  obtain ⟨j₁, j₂⟩ := TShape.le_join hΔ hx₁.wf hx₂.wf hcj
  have hB₁ := hbody₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, j₁⟩)
  have hB₂ := hbody₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, j₂⟩)
  -- the slot and the code keep their names through the join, so the
  -- extended stage is admissible
  have hjc := TShape.WF.join hΔ hcd hslotY₁.2 hslotY₂.2
  have ⟨_, hA⟩ := hAt
  obtain ⟨s, hws, hs, hs₁, hs₂⟩ :=
    ihb (hAdm.cons_slot hA (hYt.subst hΔ hAdm.stage) hdcI ⟨hjd, hjc⟩) hB₁ hB₂
  exact ⟨s, hws, .Y hjx hdcI hdcty ⟨hjd, hjc⟩ hs hAt hYt, hs₁, hs₂⟩

theorem dir_Y {Γ : List Term} {A b : Term} (ihA : DirAt Γ A) (ihb : DirAt (A :: Γ) b) :
    DirAt Γ (.Y A b) :=
  fun _ _ _ hAdm _ _ h₁ h₂ => dir_Y_aux h₁ rfl hAdm ihA ihb h₂

/-- Directedness for `.refl`: every `refl`-approximant is below the one
`refl`-shape.  At `r = false` there is no `refl` rule and `cases` leaves
only `bot`. -/
theorem dir_refl {Γ : List Term} {a : Term} {r : Bool} : DirAt Γ (.refl r a) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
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
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have W := hAdm.stage
  have hwρ : ρ.WF Δ _ := hAdm.wf
  cases h₁ with
  | bot => exact ⟨_, h₂.wf, h₂, TShape.bot_le' rfl, TShape.LE.refl h₂.wf⟩
  | tr hle₁ hX₁ ha₁ hb₁ hA₁ hslotv₁ hC₁ hcb₁ hslotc₁ hH₁ heq₁ hAt hat hbt
  cases h₂ with
  | bot =>
    refine ⟨_, hX₁.wf, ?_, hle₁, TShape.bot_le' rfl⟩
    exact .tr (.refl hX₁.wf) hX₁ ha₁ hb₁ hA₁ hslotv₁ hC₁ hcb₁ hslotc₁ hH₁ heq₁ hAt hat hbt
  | tr hle₂ hX₂ ha₂ hb₂ hA₂ hslotv₂ hC₂ hcb₂ hslotc₂ hH₂
  -- the witness: the join interprets both endpoints
  have ⟨hcv, hav⟩ := iha.join hAdm ha₁ ha₂
  have ⟨_, hbv⟩ := ihb.join hAdm hb₁ hb₂
  have hwv := TShape.WF.join hΔ hcv ha₁.wf ha₂.wf
  have hvle := TShape.le_join hΔ ha₁.wf ha₂.wf hcv
  -- its type
  have ⟨hcA, hAv⟩ := ihA.join hAdm hA₁ hA₂
  have hvA₁ := hslotv₁.1.hasType.isType
  have hvA₂ := hslotv₂.1.hasType.isType
  have hvAty := TShape.HasType.join hΔ hcA (.of_isType hvA₁) (.of_isType hvA₂)
  have hvAle := TShape.le_join hΔ hvA₁.wf.1 hvA₂.wf.1 hcA
  have hty := (hslotv₁.1.mono_r hΔ hvAle.1 hvAty).join hΔ hcv (hslotv₂.1.mono_r hΔ hvAle.2 hvAty)
  -- the motive, at the joined slot, which is admissible: the slot and its
  -- type keep their names through the joins
  have hvcj := TShape.WF.join hΔ hcA hslotv₁.2 hslotv₂.2
  have hAdm' := hAdm.cons_slot hA (hb.subst hΔ W) hAv ⟨hty, hvcj⟩
  have hC₁' := hC₁.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hvle.1⟩)
  have hC₂' := hC₂.mono_val hΔ (Valuation.LE.push.2 ⟨.refl hwρ, hvle.2⟩)
  have ⟨hccb, hcbv⟩ := ihC.join hAdm' hC₁' hC₂'
  have hcbty := TShape.HasType.join hΔ hccb (.of_isType hcb₁) (.of_isType hcb₂)
  have hcble := TShape.le_join hΔ hcb₁.wf.1 hcb₂.wf.1 hccb
  -- the transported shape
  have ⟨hcm, hXv⟩ := ihX.join hAdm hX₁ hX₂
  have hm'ty :=
    (hslotc₁.1.mono_r hΔ hcble.1 hcbty).join hΔ hcm (hslotc₂.1.mono_r hΔ hcble.2 hcbty)
  have hm'le := TShape.le_join hΔ hslotc₁.1.hasType.wf.1 hslotc₂.1.hasType.wf.1 hcm
  -- and the proof premise, by `H`'s own directedness
  have hwm' := TShape.WF.join hΔ hcm hslotc₁.1.hasType.wf.1 hslotc₂.1.hasType.wf.1
  have hcbcj := TShape.WF.join hΔ hccb hslotc₁.2 hslotc₂.2
  refine ⟨_, hwm', ?_, hle₁.trans hΔ hm'le.1, hle₂.trans hΔ hm'le.2⟩
  exact .tr (.refl hwm') hXv hav hbv hAv ⟨hty, hvcj⟩ hcbv hcbty ⟨hm'ty, hcbcj⟩ hH₁ heq₁ hAt hat hbt

/-- Directedness survives weakening: the weakened term's approximants
are the original's at the restricted stage. -/
theorem DirAt.weak' {Γ Γ' : List Term} {l : Lift} {t T : Term} (hΓ : ⊢ Γ) (ht : Γ ⊢ t : T)
    (WΓ : Ctx.Lift' l Γ Γ') (h : DirAt Γ t) : DirAt Γ' (t.lift' l) := by
  intro Δ σ ρ hAdm m₁ m₂ h₁ h₂
  have hΔ := hAdm.ctx
  have h₁' := h₁.unweak hΔ hΓ ht WΓ hAdm.stage (fun _ => rfl)
  have h₂' := h₂.unweak hΔ hΓ ht WΓ hAdm.stage (fun _ => rfl)
  obtain ⟨s, hws, hs, hl₁, hl₂⟩ := h (hAdm.unlift hΔ hΓ WΓ hAdm.stage) h₁' h₂'
  exact ⟨s, hws, hs.weak' hΓ WΓ (fun _ => rfl), hl₁, hl₂⟩

/-- Every in-range slot of `θ : Γ' → Γ` is directed. -/
def Subst.Dir (Γ' : List Term) (θ : Subst) (Γ : List Term) : Prop :=
  ∀ {i A}, Lookup Γ i A → DirAt Γ' (θ i)

theorem Subst.Dir.lift {Γ Γ' : List Term} {θ : Subst} {A : Term} (hΓ' : ⊢ Γ')
    (Wθ : Ctx.SubstEq Γ' θ θ Γ) (hθ : θ.Dir Γ' Γ) : θ.lift.Dir (A.subst θ :: Γ') (A :: Γ)
  | _, _, .zero => dir_bvar .zero
  | _, _, .succ hlk => (hθ hlk).weak' hΓ' (Wθ.lookup hlk).hasType.1 (.skip .refl)

theorem Subst.Dir.one {Γ : List Term} {A a : Term} (ha : DirAt Γ a) :
    (Subst.one a).Dir Γ (A :: Γ)
  | _, _, .zero => ha
  | _, _, .succ hlk => dir_bvar hlk

/-- Two valuations approximating one substitution join slotwise, each
slot by its term's directedness. -/
theorem Valuation.Approx.join {Δ Γ Γ' : List Term} {θ σ ρ ρ₁ ρ₂} (hAdm : Adm Δ Γ' σ ρ)
    (hθ : θ.Dir Γ' Γ)
    (h₁ : Approx Δ Γ' Γ θ σ ρ ρ₁) (h₂ : Approx Δ Γ' Γ θ σ ρ ρ₂) :
    Approx Δ Γ' Γ θ σ ρ (ρ₁.join ρ₂) ∧
      LE Δ Γ ρ₁ (ρ₁.join ρ₂) ∧ LE Δ Γ ρ₂ (ρ₁.join ρ₂) := by
  have key {{i A}} (hlk : Lookup Γ i A) : Interp Δ Γ' (θ i) σ ρ ((ρ₁.join ρ₂) i) ∧
      TShape.LE Δ (ρ₁ i) ((ρ₁.join ρ₂) i) ∧ TShape.LE Δ (ρ₂ i) ((ρ₁.join ρ₂) i) := by
    obtain ⟨hc, hj⟩ := (hθ hlk).join hAdm (h₁ hlk) (h₂ hlk)
    obtain ⟨hl₁, hl₂⟩ := TShape.le_join hAdm.ctx (h₁ hlk).wf (h₂ hlk).wf hc
    exact ⟨hj, hl₁, hl₂⟩
  exact ⟨fun {_ _} hlk => (key hlk).1, fun {_ _} hlk => (key hlk).2.1,
    fun {_ _} hlk => (key hlk).2.2⟩

/-- And a list of them folds to one. -/
theorem Valuation.Approx.foldr {Δ Γ Γ' : List Term} {θ σ ρ} (hAdm : Adm Δ Γ' σ ρ)
    (hθ : θ.Dir Γ' Γ) {l : List Valuation}
    (h : ∀ ρ' ∈ l, Approx Δ Γ' Γ θ σ ρ ρ') :
    Approx Δ Γ' Γ θ σ ρ (l.foldr Valuation.join Valuation.nil) ∧
      ∀ ρ' ∈ l, ρ'.LE Δ Γ (l.foldr .join .nil) := by
  induction l with | nil => exact ⟨nil, by simp⟩ | cons ρ₀ l ih
  obtain ⟨hrest, hle⟩ := ih (fun ρ' hρ' => h ρ' (by simp [hρ']))
  obtain ⟨hj, hl₁, hl₂⟩ := join hAdm hθ (h ρ₀ (by simp)) hrest
  refine ⟨hj, fun ρ' hρ' => ?_⟩
  match List.mem_cons.1 hρ' with
  | .inl rfl => exact hl₁
  | .inr hm => exact fun {_ _} hlk => (hle ρ' hm hlk).trans hAdm.ctx (hl₂ hlk)

/-- Directedness over a list: finitely many approximants of one term have
one above them all.  `DirAt.join` iterated, with `⊥` at the empty
list — what η needs, since the expansion's graph is finite. -/
theorem DirAt.list_ub {Δ Γ : List Term} {t σ ρ} (hdir : DirAt Γ t) (hAdm : Adm Δ Γ σ ρ)
    {α : Type} {ms : α → TShape} (l : List α) (hl : ∀ a ∈ l, Interp Δ Γ t σ ρ (ms a)) :
    ∃ s, s.WF Δ ∧ Interp Δ Γ t σ ρ s ∧ ∀ a ∈ l, (ms a).LE Δ s := by
  induction l with | nil => exact ⟨.bot, trivial, .bot, nofun⟩ | cons a l ih
  obtain ⟨s, hws, hs, hle⟩ := ih (fun b hb => hl b (.tail _ hb))
  have ha := hl a (.head _)
  have hΔ := hAdm.ctx
  obtain ⟨hc, hj⟩ := hdir.join hAdm ha hs
  obtain ⟨hla, hls⟩ := TShape.le_join hΔ ha.wf hws hc
  refine ⟨_, ha.wf.join hΔ hc hws, hj, fun b hb => ?_⟩
  cases hb with
  | head => exact hla
  | tail _ hb => exact (hle b hb).trans hΔ hls
