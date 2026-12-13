import DomainSemantics.Token

/-! # The interpretation

`Interp Δ σ ρ e x` says that the token `x` is an observation of the term `e` at the stage `Δ`,
under the substitution `σ` (from the context of `e` to `Δ`) and the token environment `ρ`
(`observations.tex`, Definition 4.1). The interpretation of `e` is an ideal of tokens, and the
relation presents it the way `Token.LE` presents the order: `bot` and `join` are constructors,
and every other constructor is a generator with the case of `LE` below it inlined. Heads
compare by `Label.Equiv`, acceptances by `Same` keys and equivalent contents, and rows by
`Same` keys and a larger input. Below an atomic token, `cases` on `Interp` then leaves only
the generators of the term's own former, with `bot` and `join` refuted by atomicity.

Downward closure is a theorem (`Interp.le`), proved like `Token.LE.trans`: it suffices for
atomic tokens (`Interp.atom_le`), where it is transitivity in the inlined case.

The universes have no head: `sort true` accepts every token, and `sort false` every token with
no acceptance among its join components. `star` and `refl false` denote `↓⊥` (only `bot`), and
`refl true` its head, so that a variable proof of an identity is not definitionally `refl`. -/

namespace DomainSemantics

/-- A token environment: a token for each variable. -/
def Valuation := Nat → Token

/-- Extend an environment by a token for the new variable `0`. -/
def Valuation.push (ρ : Valuation) (w : Token) : Valuation
  | 0 => w
  | i+1 => ρ i

/-- Read an environment along a lift. -/
def Valuation.lift_l (l : Lift) (ρ : Valuation) : Valuation := fun i => ρ (l.liftVar i)

theorem Valuation.lift_l_push {ρ : Valuation} : (ρ.lift_l l).push w = (ρ.push w).lift_l l.cons :=
  funext fun | 0 | _+1 => rfl

/-- Every token of the environment is well formed. -/
def Valuation.WF (Δ : List Term) (ρ : Valuation) : Prop := ∀ i, (ρ i).WF Δ

/-- Environments are ordered pointwise. -/
def Valuation.LE (Δ : List Term) (ρ ρ' : Valuation) : Prop := ∀ i, (ρ i).LE Δ (ρ' i)

theorem Valuation.LE.push (h : LE Δ ρ ρ') (hw : w.LE Δ w') : LE Δ (ρ.push w) (ρ'.push w')
  | 0 => hw
  | _+1 => h _

namespace Token

/-- No join component of the token is an acceptance token. Read as a code, such a token
accepts nothing. -/
def NoAccept : Token → Prop
  | accept .. => False
  | join x y => x.NoAccept ∧ y.NoAccept
  | _ => True

theorem NoAccept.anti (h : LE Γ x y) (hy : y.NoAccept) : x.NoAccept := by
  induction h with
  | join _ _ _ _ ih₁ ih₂ => exact ⟨ih₁ hy, ih₂ hy⟩
  | inl _ _ ih => exact ih hy.1
  | inr _ _ ih => exact ih hy.2
  | accept => cases hy
  | _ => trivial

end Token

open Token

variable {Δ : List Term}

/-- `Interp Δ σ ρ e x`: the token `x` is an observation of `e` at the stage `Δ`, under the
substitution `σ` and the token environment `ρ`. -/
inductive Interp (Δ : List Term) : Subst → Valuation → Term → Token → Prop where
  | bot : Interp Δ σ ρ e .bot
  | join : Interp Δ σ ρ e x → Interp Δ σ ρ e y → x ≠ .bot → y ≠ .bot →
    Interp Δ σ ρ e (.join x y)
  | bvar : Token.LE Δ x (ρ i) → Interp Δ σ ρ (.bvar i) x
  /-- `Type` accepts every token. -/
  | type : Same Δ D t' .type t → y.WF Δ → Interp Δ σ ρ .type (.accept D t' y)
  /-- `Prop` accepts the codes that accept nothing. -/
  | prop : Same Δ D t' .prop t → y.WF Δ → y.NoAccept → Interp Δ σ ρ .prop (.accept D t' y)
  | unit : Label.Equiv Δ l (.unit r) → Interp Δ σ ρ (.unit r) (.head l)
  | nat : Label.Equiv Δ l .nat → Interp Δ σ ρ .nat (.head l)
  | nat_zero : Same Δ D t' .nat .zero → Token.Equiv Δ y (.head .zero) →
    Interp Δ σ ρ .nat (.accept D t' y)
  /-- `nat` accepts a successor at `succ n` when the predecessor realizes `n`. -/
  | nat_succ : Same Δ D t' .nat (.succ n) → Interp Δ σ ρ .nat T → HasType Δ n .nat w T →
    Token.Equiv Δ y (sup (.head .succ) (lefts w)) → Interp Δ σ ρ .nat (.accept D t' y)
  | zero : Label.Equiv Δ l .zero → Interp Δ σ ρ .zero (.head l)
  | succ : Label.Equiv Δ l .succ → Interp Δ σ ρ (.succ n) (.head l)
  | succ_left : Interp Δ σ ρ n x → x.Atomic → Interp Δ σ ρ (.succ n) (.left x)
  /-- Application looks up the rows of the function at the argument. -/
  | app : Interp Δ σ ρ f (.row D (a.subst σ) w y) → Interp Δ σ ρ a w → Interp Δ σ ρ (.app f a) y
  /-- A row of `λ` at an argument `u` whose input realizes `u`, or a larger input. -/
  | lam : Same Δ D u' (A.subst σ) u → Interp Δ σ ρ A T → HasType Δ u (A.subst σ) w T →
    w.LE Δ w' → Interp Δ (σ.cons u) (ρ.push w) b y → y.Atomic →
    Interp Δ σ ρ (.lam A b) (.row D u' w' y)
  | forallE : Label.Equiv Δ l (.forallE (A.subst σ) (B.subst σ.lift)) →
    Interp Δ σ ρ (.forallE A B) (.head l)
  /-- A Π-type accepts the rows at an argument whose input realizes the argument and whose
  outputs, not none, realize the application. -/
  | forallE_accept : Same Δ D f' (.forallE (A.subst σ) (B.subst σ.lift)) f →
    Interp Δ σ ρ A T → HasType Δ u (A.subst σ) w T →
    Interp Δ (σ.cons u) (ρ.push w) B T' → HasType Δ (.app f u) (B.subst (σ.cons u)) v T' →
    v ≠ .bot → Token.Equiv Δ y (rows (A.subst σ) u w v) →
    Interp Δ σ ρ (.forallE A B) (.accept D f' y)
  | sigma : Label.Equiv Δ l (.sigma (A.subst σ) (B.subst σ.lift)) →
    Interp Δ σ ρ (.sigma A B) (.head l)
  /-- A Σ-type accepts a pair of realizers of the projections. -/
  | sigma_accept : Same Δ D p' (.sigma (A.subst σ) (B.subst σ.lift)) p →
    Interp Δ σ ρ A T → HasType Δ (.fst p) (A.subst σ) w T →
    Interp Δ (σ.cons (.fst p)) (ρ.push w) B T' →
    HasType Δ (.snd p) (B.subst (σ.cons (.fst p))) v T' →
    Token.Equiv Δ y (sup (lefts w) (rights v)) → Interp Δ σ ρ (.sigma A B) (.accept D p' y)
  | pair_left : Interp Δ σ ρ a x → x.Atomic → Interp Δ σ ρ (.pair A B a b) (.left x)
  | pair_right : Interp Δ σ ρ b x → x.Atomic → Interp Δ σ ρ (.pair A B a b) (.right x)
  | fst : Interp Δ σ ρ p (.left x) → Interp Δ σ ρ (.fst p) x
  | snd : Interp Δ σ ρ p (.right x) → Interp Δ σ ρ (.snd p) x
  | natCase_zero : Interp Δ σ ρ M (.head .zero) → Δ ⊢ M.subst σ ≡ .zero : .nat →
    Interp Δ σ ρ a x → Interp Δ σ ρ (.natCase C M a b) x
  /-- The successor branch, at a predecessor `n` whose realizer `w` is the predecessor of the
  numeral. -/
  | natCase_succ : Interp Δ σ ρ M (.head .succ) → Interp Δ σ ρ M (lefts w) →
    Δ ⊢ M.subst σ ≡ .succ n : .nat → Interp Δ σ ρ .nat T → HasType Δ n .nat w T →
    Interp Δ (σ.cons n) (ρ.push w) b x → Interp Δ σ ρ (.natCase C M a b) x
  /-- A step of the fixed point: the body at a realizer of the fixed point drawn from its own
  observations. -/
  | Y : Interp Δ σ ρ A T → HasType Δ ((Term.Y A b).subst σ) (A.subst σ) w T →
    Interp Δ σ ρ (.Y A b) w → Interp Δ (σ.cons ((Term.Y A b).subst σ)) (ρ.push w) b x →
    Interp Δ σ ρ (.Y A b) x
  | id : Label.Equiv Δ l (.id r (A.subst σ) (a.subst σ) (b.subst σ)) →
    Interp Δ σ ρ (.id r A a b) (.head l)
  /-- A proof-relevant identity type accepts `refl` when its endpoints are equal. -/
  | id_refl : Same Δ D t' (.id true (A.subst σ) (a.subst σ) (b.subst σ)) (.refl true (a.subst σ)) →
    Δ ⊢ a.subst σ ≡ b.subst σ : A.subst σ → Token.Equiv Δ y (.head .refl) →
    Interp Δ σ ρ (.id true A a b) (.accept D t' y)
  | refl : Label.Equiv Δ l .refl → Interp Δ σ ρ (.refl true a) (.head l)
  /-- Transport passes the observations of the transported term that realize the transport at
  the motive read at the target endpoint. -/
  | tr : Interp Δ σ ρ X w → Interp Δ σ ρ b n →
    Interp Δ (σ.cons (b.subst σ)) (ρ.push n) C T →
    HasType Δ ((Term.tr r A a b C X H).subst σ) (C.subst (σ.cons (b.subst σ))) w T →
    y.LE Δ w → Interp Δ σ ρ (.tr r A a b C X H) y

namespace Interp

/-- An observation is well formed. -/
theorem wf (h : Interp Δ σ ρ e x) : x.WF Δ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join ih₁ ih₂ hx hy
  | bvar h | tr _ _ _ _ h => exact h.wf.1
  | type s hy | prop s hy => exact .accept s.1.hasType.1 hy
  | unit el | nat el | zero el | succ el | forallE el | sigma el | id el | refl el =>
    exact .head el.wf.1
  | nat_zero s e | nat_succ s _ _ e | forallE_accept s _ _ _ _ _ e | sigma_accept s _ _ _ _ e
  | id_refl s _ e => exact .accept s.1.hasType.1 e.1.wf.1
  | succ_left _ hx ih | pair_left _ hx ih => exact .left ih hx
  | pair_right _ hx ih => exact .right ih hx
  | app _ _ ih => let .row _ _ hy _ := ih; exact hy
  | lam s _ _ hw _ hy _ ih => exact .row s.1.hasType.1 hw.wf.2 ih hy
  | fst _ ih => let .left hx _ := ih; exact hx
  | snd _ ih => let .right hx _ := ih; exact hx
  | natCase_zero _ _ _ _ ih | natCase_succ _ _ _ _ _ _ _ _ _ ih | Y _ _ _ _ _ _ ih => exact ih

/-- Downward closure at atomic tokens: transitivity in the inlined case of `LE`. -/
theorem atom_le (hΔ : ⊢ Δ) (h : Interp Δ σ ρ e x) :
    ∀ {a}, a.Atomic → a.LE Δ x → Interp Δ σ ρ e a := by
  induction h with
  | bot => exact fun ha h => (ha.ne_bot h.eq_bot).elim
  | join _ _ _ _ ih₁ ih₂ => exact fun ha h => (h.atomic_join ha).elim (ih₁ ha) (ih₂ ha)
  | bvar h => exact fun _ h' => .bvar (h'.trans hΔ h)
  | type s => exact fun _ (.accept s' b₁ _) => .type (s'.trans s) b₁.wf.1
  | prop s _ hn => exact fun _ (.accept s' b₁ _) => .prop (s'.trans s) b₁.wf.1 (hn.anti b₁)
  | unit el => exact fun _ (.head el') => .unit (el'.trans hΔ el)
  | nat el => exact fun _ (.head el') => .nat (el'.trans hΔ el)
  | zero el => exact fun _ (.head el') => .zero (el'.trans hΔ el)
  | succ el => exact fun _ (.head el') => .succ (el'.trans hΔ el)
  | forallE el => exact fun _ (.head el') => .forallE (el'.trans hΔ el)
  | sigma el => exact fun _ (.head el') => .sigma (el'.trans hΔ el)
  | id el => exact fun _ (.head el') => .id (el'.trans hΔ el)
  | refl el => exact fun _ (.head el') => .refl (el'.trans hΔ el)
  | nat_zero s e =>
    exact fun _ (.accept s' b₁ b₂) => .nat_zero (s'.trans s) (Equiv.trans hΔ ⟨b₁, b₂⟩ e)
  | nat_succ s hT hn e =>
    exact fun _ (.accept s' b₁ b₂) => .nat_succ (s'.trans s) hT hn (Equiv.trans hΔ ⟨b₁, b₂⟩ e)
  | forallE_accept s hA hu hB hv hne e =>
    exact fun _ (.accept s' b₁ b₂) =>
      .forallE_accept (s'.trans s) hA hu hB hv hne (Equiv.trans hΔ ⟨b₁, b₂⟩ e)
  | sigma_accept s hA hu hB hv e =>
    exact fun _ (.accept s' b₁ b₂) =>
      .sigma_accept (s'.trans s) hA hu hB hv (Equiv.trans hΔ ⟨b₁, b₂⟩ e)
  | id_refl s he e =>
    exact fun _ (.accept s' b₁ b₂) => .id_refl (s'.trans s) he (Equiv.trans hΔ ⟨b₁, b₂⟩ e)
  | succ_left _ _ ih => exact fun _ (.left b ha _) => .succ_left (ih ha b) ha
  | pair_left _ _ ih => exact fun _ (.left b ha _) => .pair_left (ih ha b) ha
  | pair_right _ _ ih => exact fun _ (.right b ha _) => .pair_right (ih ha b) ha
  | app hf hw ihf =>
    let .row ht hwf _ hy := hf.wf
    intro _ ha h
    exact .app (ihf trivial (.row (.refl hΔ ht) (.refl hΔ hwf) h ha hy)) hw
  | lam s hA hu hw _ _ _ ih =>
    exact fun _ (.row s' bi bo ha _) => .lam (s'.trans s) hA hu (hw.trans hΔ bi) (ih ha bo) ha
  | fst hp ih =>
    let .left _ hx := hp.wf
    intro _ ha h
    exact .fst (ih trivial (.left h ha hx))
  | snd hp ih =>
    let .right _ hx := hp.wf
    intro _ ha h
    exact .snd (ih trivial (.right h ha hx))
  | natCase_zero hM he _ _ ih => exact fun ha h => .natCase_zero hM he (ih ha h)
  | natCase_succ hM hMw he hT hn _ _ _ _ ih =>
    exact fun ha h => .natCase_succ hM hMw he hT hn (ih ha h)
  | Y hA hw hY _ _ _ ih => exact fun ha h => .Y hA hw hY (ih ha h)
  | tr hX hb hC hw hyw => exact fun _ h => .tr hX hb hC hw (h.trans hΔ hyw)

/-- An interpretation is downward closed. -/
theorem le (hΔ : ⊢ Δ) (h : Interp Δ σ ρ e x) (hyx : y.LE Δ x) : Interp Δ σ ρ e y := by
  induction y with
  | bot => exact .bot
  | join _ _ ih₁ ih₂ =>
    let .join _ _ h₁ h₂ := hyx.wf.1
    exact .join (ih₁ hyx.join_inv.1) (ih₂ hyx.join_inv.2) h₁ h₂
  | _ => exact h.atom_le hΔ trivial hyx

/-- Observations transfer when their atomic ones do. -/
theorem of_atom (hΔ : ⊢ Δ) (H : ∀ {a}, a.Atomic → Interp Δ σ ρ e a → Interp Δ σ' ρ' e' a)
    (h : Interp Δ σ ρ e x) : Interp Δ σ' ρ' e' x := by
  induction x with
  | bot => exact .bot
  | join x y ih₁ ih₂ =>
    have hj := h.wf
    let .join h₁ h₂ e₁ e₂ := hj
    refine .join (ih₁ ?_) (ih₂ ?_) e₁ e₂
    · exact h.le hΔ (.inl (.refl hΔ h₁) hj)
    · exact h.le hΔ (.inr (.refl hΔ h₂) hj)
  | _ => exact H trivial h

theorem sup (hx : Interp Δ σ ρ e x) (hy : Interp Δ σ ρ e y) : Interp Δ σ ρ e (x.sup y) := by
  obtain rfl | ex := Decidable.em (x = .bot)
  · exact hy
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact sup_bot_right ▸ hx
  exact sup_of_ne ex ey ▸ .join hx hy ex ey

/-- The interpretation is monotone in the environment. -/
theorem mono (hΔ : ⊢ Δ) (h : Interp Δ σ ρ e x) (hρ : ρ.LE Δ ρ') : Interp Δ σ ρ' e x := by
  induction h generalizing ρ' with
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ hρ) (ih₂ hρ) hx hy
  | bvar h => exact .bvar (h.trans hΔ (hρ _))
  | type s hy => exact .type s hy
  | prop s hy hn => exact .prop s hy hn
  | unit el => exact .unit el
  | nat el => exact .nat el
  | zero el => exact .zero el
  | succ el => exact .succ el
  | forallE el => exact .forallE el
  | sigma el => exact .sigma el
  | id el => exact .id el
  | refl el => exact .refl el
  | nat_zero s e => exact .nat_zero s e
  | id_refl s he e => exact .id_refl s he e
  | nat_succ s _ hn e ih => exact .nat_succ s (ih hρ) hn e
  | succ_left _ ha ih => exact .succ_left (ih hρ) ha
  | pair_left _ ha ih => exact .pair_left (ih hρ) ha
  | pair_right _ ha ih => exact .pair_right (ih hρ) ha
  | fst _ ih => exact .fst (ih hρ)
  | snd _ ih => exact .snd (ih hρ)
  | app _ _ ihf iha => exact .app (ihf hρ) (iha hρ)
  | lam s _ hu hw _ hy ihA ihb =>
    exact .lam s (ihA hρ) hu hw (ihb (hρ.push (.refl hΔ hu.wf))) hy
  | forallE_accept s _ hu _ hv hne e ihA ihB =>
    exact .forallE_accept s (ihA hρ) hu (ihB (hρ.push (.refl hΔ hu.wf))) hv hne e
  | sigma_accept s _ hu _ hv e ihA ihB =>
    exact .sigma_accept s (ihA hρ) hu (ihB (hρ.push (.refl hΔ hu.wf))) hv e
  | natCase_zero _ he _ ihM iha => exact .natCase_zero (ihM hρ) he (iha hρ)
  | natCase_succ _ _ he _ hn _ ihM ihw ihT ihb =>
    exact .natCase_succ (ihM hρ) (ihw hρ) he (ihT hρ) hn (ihb (hρ.push (.refl hΔ hn.wf)))
  | Y _ hw _ _ ihA ihY ihb => exact .Y (ihA hρ) hw (ihY hρ) (ihb (hρ.push (.refl hΔ hw.wf)))
  | tr _ hb _ hw hyw ihX ihb ihC =>
    exact .tr (ihX hρ) (ihb hρ) (ihC (hρ.push (.refl hΔ hb.wf))) hw hyw

/-- Renaming, from the renamed environment to the lifted term. -/
theorem lift'_of (h : Interp Δ (σ.lift_l l) (ρ.lift_l l) e x) : Interp Δ σ ρ (e.lift' l) x := by
  generalize hσ : σ.lift_l l = σ' at h
  generalize hρ : ρ.lift_l l = ρ' at h
  induction h generalizing σ ρ l with
    (subst hσ hρ; try simp only [Subst.lift_l_lift, Subst.lift_l_cons, ← subst_lift'] at *)
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ rfl rfl) (ih₂ rfl rfl) hx hy
  | bvar h => exact .bvar h
  | type s hy => exact .type s hy
  | prop s hy hn => exact .prop s hy hn
  | unit el => exact .unit el
  | nat el => exact .nat el
  | zero el => exact .zero el
  | succ el => exact .succ el
  | forallE el => exact .forallE el
  | sigma el => exact .sigma el
  | id el => exact .id el
  | refl el => exact .refl el
  | nat_zero s e => exact .nat_zero s e
  | id_refl s he e => exact .id_refl s he e
  | nat_succ s _ hn e ih => exact .nat_succ s (ih rfl rfl) hn e
  | succ_left _ ha ih => exact .succ_left (ih rfl rfl) ha
  | pair_left _ ha ih => exact .pair_left (ih rfl rfl) ha
  | pair_right _ ha ih => exact .pair_right (ih rfl rfl) ha
  | fst _ ih => exact .fst (ih rfl rfl)
  | snd _ ih => exact .snd (ih rfl rfl)
  | app _ _ ihf iha => exact .app (ihf rfl rfl) (iha rfl rfl)
  | lam s _ hu hw _ hy ihA ihb =>
    exact .lam s (ihA rfl rfl) hu hw (ihb rfl Valuation.lift_l_push.symm) hy
  | forallE_accept s _ hu _ hv hne e ihA ihB =>
    exact .forallE_accept s (ihA rfl rfl) hu (ihB rfl Valuation.lift_l_push.symm) hv hne e
  | sigma_accept s _ hu _ hv e ihA ihB =>
    exact .sigma_accept s (ihA rfl rfl) hu (ihB rfl Valuation.lift_l_push.symm) hv e
  | natCase_zero _ he _ ihM iha => exact .natCase_zero (ihM rfl rfl) he (iha rfl rfl)
  | natCase_succ _ _ he _ hn _ ihM ihw ihT ihb =>
    exact .natCase_succ (ihM rfl rfl) (ihw rfl rfl) he (ihT rfl rfl) hn
      (ihb rfl Valuation.lift_l_push.symm)
  | Y _ hw _ _ ihA ihY ihb =>
    exact .Y (ihA rfl rfl) hw (ihY rfl rfl) (ihb rfl Valuation.lift_l_push.symm)
  | tr _ _ _ hw hyw ihX ihb ihC =>
    exact .tr (ihX rfl rfl) (ihb rfl rfl) (ihC rfl Valuation.lift_l_push.symm) hw hyw

set_option hygiene false in
/-- Invert the term `e.lift' l` at a generator, and read the keys at the renamed substitution. -/
local macro "unlift" : tactic => `(tactic|
  ((cases e <;> cases he) <;>
    try simp only [subst_lift', ← Subst.lift_l_lift, ← Subst.lift_l_cons] at *))

/-- Renaming, from the lifted term to the renamed environment. -/
theorem of_lift' (h : Interp Δ σ ρ (e.lift' l) x) : Interp Δ (σ.lift_l l) (ρ.lift_l l) e x := by
  generalize he : e.lift' l = e' at h
  have body {l : Lift} {σ : Subst} {ρ : Valuation} {b u w y}
      (ih : ∀ {e l'}, e.lift' l' = b.lift' l.cons →
        Interp Δ ((σ.cons u).lift_l l') ((ρ.push w).lift_l l') e y) :
      Interp Δ ((σ.lift_l l).cons u) ((ρ.lift_l l).push w) b y := by
    simpa only [← Subst.lift_l_cons, ← Valuation.lift_l_push] using ih rfl
  induction h generalizing e l with
  | bot => exact .bot
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ he) (ih₂ he) hx hy
  | bvar h => unlift; exact .bvar h
  | type s hy => unlift; exact .type s hy
  | prop s hy hn => unlift; exact .prop s hy hn
  | unit el => unlift; exact .unit el
  | nat el => unlift; exact .nat el
  | zero el => unlift; exact .zero el
  | succ el => unlift; exact .succ el
  | forallE el => unlift; exact .forallE el
  | sigma el => unlift; exact .sigma el
  | id el => unlift; exact .id el
  | refl el => unlift; exact .refl el
  | nat_zero s e => unlift; exact .nat_zero s e
  | id_refl s he e => unlift; exact .id_refl s he e
  | nat_succ s _ hn e ih => unlift; exact .nat_succ s (ih (e := .nat) (l := l) rfl) hn e
  | succ_left _ ha ih => unlift; exact .succ_left (ih rfl) ha
  | pair_left _ ha ih => unlift; exact .pair_left (ih rfl) ha
  | pair_right _ ha ih => unlift; exact .pair_right (ih rfl) ha
  | fst _ ih => unlift; exact .fst (ih rfl)
  | snd _ ih => unlift; exact .snd (ih rfl)
  | app _ _ ihf iha => unlift; exact .app (ihf rfl) (iha rfl)
  | lam s _ hu hw _ hy ihA ihb => unlift; exact .lam s (ihA rfl) hu hw (body ihb) hy
  | forallE_accept s _ hu _ hv hne e ihA ihB =>
    unlift; exact .forallE_accept s (ihA rfl) hu (body ihB) hv hne e
  | sigma_accept s _ hu _ hv e ihA ihB =>
    unlift; exact .sigma_accept s (ihA rfl) hu (body ihB) hv e
  | natCase_zero _ he' _ ihM iha => unlift; exact .natCase_zero (ihM rfl) he' (iha rfl)
  | natCase_succ _ _ he' _ hn _ ihM ihw ihT ihb =>
    unlift; exact .natCase_succ (ihM rfl) (ihw rfl) he' (ihT (e := .nat) (l := l) rfl) hn (body ihb)
  | Y _ hw _ _ ihA ihY ihb =>
    unlift; simp only [Term.subst, subst_lift', ← Subst.lift_l_lift] at hw ihb
    exact .Y (ihA rfl) hw (ihY rfl) (body ihb)
  | tr _ _ _ hw hyw ihX ihb ihC =>
    unlift; simp only [Term.subst, subst_lift', ← Subst.lift_l_lift] at hw
    exact .tr (ihX rfl) (ihb rfl) (body ihC) hw hyw

theorem lift'_iff : Interp Δ σ ρ (e.lift' l) x ↔ Interp Δ (σ.lift_l l) (ρ.lift_l l) e x :=
  ⟨of_lift', lift'_of⟩

theorem bvar_le (h : Interp Δ σ ρ (.bvar i) x) (hw : (ρ i).WF Δ) : x.LE Δ (ρ i) := by
  generalize e : Term.bvar i = t at h
  induction h with cases e
  | bot => exact .bot hw
  | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ hw rfl) (ih₂ hw rfl) hx hy
  | bvar h => exact h

theorem bvar_iff (hw : (ρ i).WF Δ) : Interp Δ σ ρ (.bvar i) x ↔ x.LE Δ (ρ i) :=
  ⟨(·.bvar_le hw), .bvar⟩

end Interp

/-! ## Finite support -/

namespace Valuation

/-- `ρ'` gathers an observation of `τ i` at `(σ, ρ)` for each variable `i`. -/
def Approx (Δ : List Term) (τ σ : Subst) (ρ ρ' : Valuation) : Prop :=
  ∀ i, Interp Δ σ ρ (τ i) (ρ' i)

theorem LE.trans (hΔ : ⊢ Δ) (h₁ : LE Δ ρ₁ ρ₂) (h₂ : LE Δ ρ₂ ρ₃) : LE Δ ρ₁ ρ₃ :=
  fun i => (h₁ i).trans hΔ (h₂ i)

theorem Approx.nil {P : Valuation → Prop} (hP : ∀ ρ'', P ρ'') :
    ∃ ρ', Approx Δ τ σ ρ ρ' ∧ ∀ {ρ''}, LE Δ ρ' ρ'' → P ρ'' :=
  ⟨fun _ => .bot, fun _ => .bot, fun _ => hP _⟩

theorem Approx.zip {P Q : Valuation → Prop} (hΔ : ⊢ Δ)
    (h₁ : ∃ ρ', Approx Δ τ σ ρ ρ' ∧ ∀ {ρ''}, LE Δ ρ' ρ'' → P ρ'')
    (h₂ : ∃ ρ', Approx Δ τ σ ρ ρ' ∧ ∀ {ρ''}, LE Δ ρ' ρ'' → Q ρ'') :
    ∃ ρ', Approx Δ τ σ ρ ρ' ∧ ∀ {ρ''}, LE Δ ρ' ρ'' → P ρ'' ∧ Q ρ'' := by
  obtain ⟨ρ₁, g₁, H₁⟩ := h₁
  obtain ⟨ρ₂, g₂, H₂⟩ := h₂
  refine ⟨fun i => (ρ₁ i).sup (ρ₂ i), fun i => (g₁ i).sup (g₂ i), fun hρ => ⟨H₁ ?_, H₂ ?_⟩⟩
  · exact (LE.trans hΔ fun i => Token.LE.le_sup_left hΔ (g₁ i).wf (g₂ i).wf) hρ
  · exact (LE.trans hΔ fun i => Token.LE.le_sup_right hΔ (g₁ i).wf (g₂ i).wf) hρ

theorem Approx.var (h : Interp Δ σ ρ e' x) (he : (Term.bvar i).subst τ = e') :
    ∃ ρ', Approx Δ τ σ ρ ρ' ∧ ∀ {ρ''}, LE Δ ρ' ρ'' → Interp Δ σ' ρ'' (.bvar i) x := by
  refine ⟨fun j => if j = i then x else .bot, fun j => ?_, fun hρ => .bvar (by simpa using hρ i)⟩
  by_cases hj : j = i
  · subst hj he; simpa using h
  · simpa [hj] using Interp.bot

theorem Approx.unlift (hw : w.WF Δ)
    (h : ∃ ρ', Approx Δ τ.lift (σ.cons u) (ρ.push w) ρ' ∧
      ∀ {ρ''}, LE Δ ρ' ρ'' → Interp Δ (τ.lift.comp (σ.cons u)) ρ'' b y) :
    ∃ ρ', Approx Δ τ σ ρ ρ' ∧
      ∀ {ρ''}, LE Δ ρ' ρ'' → Interp Δ ((τ.comp σ).cons u) (ρ''.push w) b y := by
  obtain ⟨ρ', g, H⟩ := h
  refine ⟨fun i => ρ' (i+1), fun i => Interp.of_lift' (g (i+1)), fun hρ => ?_⟩
  exact Subst.lift_comp_cons ▸ H fun
    | 0 => (Interp.bvar_le (ρ := ρ.push w) (g 0) hw :)
    | i+1 => hρ i

theorem Approx.lift (g : Approx Δ τ σ ρ ρ') (hΔ : ⊢ Δ) (hw : w.WF Δ) :
    Approx Δ τ.lift (σ.cons u) (ρ.push w) (ρ'.push w)
  | 0 => .bvar (.refl hΔ hw)
  | i+1 => Interp.lift'_of (g i)

end Valuation

namespace Interp

open Valuation (Approx)

set_option hygiene false in
/-- Invert the term `e.subst τ` at a generator: a variable gathers its own observation, and
otherwise the keys are read at the composite substitution. -/
local macro "unsubst" : tactic => `(tactic|
  (cases e <;> first
    | exact Approx.var h₀ he
    | cases he; try simp only [subst_subst, ← Subst.comp_lift, Subst.lift_comp_cons] at *))

/-- Substitution: an observation of `e.subst τ` is an observation of `e` at an environment of
observations of the `τ i`. From left to right this is finite support: the observation gathers
one observation of each `τ i`. -/
theorem subst_iff (hΔ : ⊢ Δ) :
    Interp Δ σ ρ (e.subst τ) x ↔ ∃ ρ', Approx Δ τ σ ρ ρ' ∧ Interp Δ (τ.comp σ) ρ' e x := by
  refine ⟨fun h => ?_, ?_⟩
  · suffices
        ∃ ρ', Approx Δ τ σ ρ ρ' ∧ ∀ {ρ''}, ρ'.LE Δ ρ'' → Interp Δ (τ.comp σ) ρ'' e x by
      obtain ⟨ρ', g, H⟩ := this
      exact ⟨ρ', g, H fun i => .refl hΔ (g i).wf⟩
    generalize he : e.subst τ = e' at h
    have h₀ := h
    induction h generalizing e τ with
    | bot => exact Approx.nil fun _ => .bot
    | join h₁ h₂ hx hy ih₁ ih₂ =>
      exact (Approx.zip hΔ (ih₁ he h₁) (ih₂ he h₂)).imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨a, b⟩ := H hρ; .join a b hx hy⟩
    | bvar => unsubst
    | type s hy => unsubst; exact Approx.nil fun _ => .type s hy
    | prop s hy hn => unsubst; exact Approx.nil fun _ => .prop s hy hn
    | unit el => unsubst; exact Approx.nil fun _ => .unit el
    | nat el => unsubst; exact Approx.nil fun _ => .nat el
    | zero el => unsubst; exact Approx.nil fun _ => .zero el
    | succ el => unsubst; exact Approx.nil fun _ => .succ el
    | forallE el => unsubst; exact Approx.nil fun _ => .forallE el
    | sigma el => unsubst; exact Approx.nil fun _ => .sigma el
    | id el => unsubst; exact Approx.nil fun _ => .id el
    | refl el => unsubst; exact Approx.nil fun _ => .refl el
    | nat_zero s e => unsubst; exact Approx.nil fun _ => .nat_zero s e
    | id_refl s he e => unsubst; exact Approx.nil fun _ => .id_refl s he e
    | nat_succ s hT hn e ih =>
      unsubst
      exact (ih (e := .nat) rfl hT).imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => .nat_succ s (H hρ) hn e⟩
    | succ_left h ha ih =>
      unsubst; exact (ih rfl h).imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => .succ_left (H hρ) ha⟩
    | pair_left h ha ih =>
      unsubst; exact (ih rfl h).imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => .pair_left (H hρ) ha⟩
    | pair_right h ha ih =>
      unsubst; exact (ih rfl h).imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => .pair_right (H hρ) ha⟩
    | fst h ih => unsubst; exact (ih rfl h).imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => .fst (H hρ)⟩
    | snd h ih => unsubst; exact (ih rfl h).imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => .snd (H hρ)⟩
    | app hf ha ihf iha =>
      unsubst
      exact (Approx.zip hΔ (ihf rfl hf) (iha rfl ha)).imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨a, b⟩ := H hρ; .app a b⟩
    | lam s hA hu hw hb hy ihA ihb =>
      unsubst
      exact (Approx.zip hΔ (ihA rfl hA) (Approx.unlift hu.wf (ihb rfl hb))).imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨a, b⟩ := H hρ; .lam s a hu hw b hy⟩
    | forallE_accept s hA hu hB hv hne e ihA ihB =>
      unsubst
      exact (Approx.zip hΔ (ihA rfl hA) (Approx.unlift hu.wf (ihB rfl hB))).imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨a, b⟩ := H hρ; .forallE_accept s a hu b hv hne e⟩
    | sigma_accept s hA hu hB hv e ihA ihB =>
      unsubst
      exact (Approx.zip hΔ (ihA rfl hA) (Approx.unlift hu.wf (ihB rfl hB))).imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨a, b⟩ := H hρ; .sigma_accept s a hu b hv e⟩
    | natCase_zero hM hz ha ihM iha =>
      unsubst
      exact (Approx.zip hΔ (ihM rfl hM) (iha rfl ha)).imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨a, b⟩ := H hρ; .natCase_zero a hz b⟩
    | natCase_succ hM hl hs hT hn hb ihM ihl ihT ihb =>
      unsubst
      have := Approx.zip hΔ (Approx.zip hΔ (ihM rfl hM) (ihl rfl hl))
        (Approx.zip hΔ (ihT (e := .nat) rfl hT) (Approx.unlift hn.wf (ihb rfl hb)))
      exact this.imp fun _ ⟨g, H⟩ =>
        ⟨g, fun hρ => let ⟨⟨a, b⟩, c, d⟩ := H hρ; .natCase_succ a b hs c hn d⟩
    | Y hA hw hY hb ihA ihY ihb =>
      unsubst; simp only [Term.subst, subst_subst, ← Subst.comp_lift] at hw hb ihb
      have := Approx.zip hΔ (Approx.zip hΔ (ihA rfl hA) (ihY (e := .Y _ _) rfl hY))
        (Approx.unlift hw.wf (ihb rfl hb))
      exact this.imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => let ⟨⟨a, b⟩, c⟩ := H hρ; .Y a hw b c⟩
    | tr hX hb hC hw hyw ihX ihb ihC =>
      unsubst; simp only [Term.subst, subst_subst, ← Subst.comp_lift] at hw
      have := Approx.zip hΔ (Approx.zip hΔ (ihX rfl hX) (ihb rfl hb))
        (Approx.unlift hb.wf (ihC rfl hC))
      exact this.imp fun _ ⟨g, H⟩ => ⟨g, fun hρ => let ⟨⟨a, b⟩, c⟩ := H hρ; .tr a b c hw hyw⟩
  · rintro ⟨ρ', g, h⟩
    generalize hσ : τ.comp σ = σ' at h
    induction h generalizing σ ρ τ with
      (subst hσ; try simp only [Subst.comp_lift, ← Subst.lift_comp_cons, ← subst_subst] at *)
    | bot => exact .bot
    | join _ _ hx hy ih₁ ih₂ => exact .join (ih₁ g rfl) (ih₂ g rfl) hx hy
    | bvar h => exact (g _).le hΔ h
    | type s hy => exact .type s hy
    | prop s hy hn => exact .prop s hy hn
    | unit el => exact .unit el
    | nat el => exact .nat el
    | zero el => exact .zero el
    | succ el => exact .succ el
    | forallE el => exact .forallE el
    | sigma el => exact .sigma el
    | id el => exact .id el
    | refl el => exact .refl el
    | nat_zero s e => exact .nat_zero s e
    | id_refl s he e => exact .id_refl s he e
    | nat_succ s _ hn e ih => exact .nat_succ s (ih g rfl) hn e
    | succ_left _ ha ih => exact .succ_left (ih g rfl) ha
    | pair_left _ ha ih => exact .pair_left (ih g rfl) ha
    | pair_right _ ha ih => exact .pair_right (ih g rfl) ha
    | fst _ ih => exact .fst (ih g rfl)
    | snd _ ih => exact .snd (ih g rfl)
    | app _ _ ihf iha => exact .app (ihf g rfl) (iha g rfl)
    | lam s _ hu hw _ hy ihA ihb => exact .lam s (ihA g rfl) hu hw (ihb (g.lift hΔ hu.wf) rfl) hy
    | forallE_accept s _ hu _ hv hne e ihA ihB =>
      exact .forallE_accept s (ihA g rfl) hu (ihB (g.lift hΔ hu.wf) rfl) hv hne e
    | sigma_accept s _ hu _ hv e ihA ihB =>
      exact .sigma_accept s (ihA g rfl) hu (ihB (g.lift hΔ hu.wf) rfl) hv e
    | natCase_zero _ hz _ ihM iha => exact .natCase_zero (ihM g rfl) hz (iha g rfl)
    | natCase_succ _ _ hs _ hn _ ihM ihl ihT ihb =>
      exact .natCase_succ (ihM g rfl) (ihl g rfl) hs (ihT g rfl) hn (ihb (g.lift hΔ hn.wf) rfl)
    | Y _ hw _ _ ihA ihY ihb => exact .Y (ihA g rfl) hw (ihY g rfl) (ihb (g.lift hΔ hw.wf) rfl)
    | tr _ hb _ hw hyw ihX ihb ihC =>
      exact .tr (ihX g rfl) (ihb g rfl) (ihC (g.lift hΔ hb.wf) rfl) hw hyw

/-- Instantiation: an observation of `b.inst a` is an observation of `b` with the bound
variable read at a single observation of `a`. -/
theorem inst_iff (hΔ : ⊢ Δ) (hρ : ρ.WF Δ) :
    Interp Δ σ ρ (b.inst a) x ↔
    ∃ w, Interp Δ σ ρ a w ∧ Interp Δ (σ.cons (a.subst σ)) (ρ.push w) b x := by
  have e : (Subst.one a).comp σ = σ.cons (a.subst σ) := by simp [Subst.cons_comp]
  rw [Term.inst, subst_iff hΔ, e]
  refine ⟨fun ⟨ρ', g, h⟩ => ⟨_, g 0, h.mono hΔ ?_⟩, fun ⟨w, ha, hb⟩ => ⟨_, ?_, hb⟩⟩
  · exact fun | 0 => .refl hΔ (g 0).wf | i+1 => bvar_le (ρ := ρ) (g (i+1)) (hρ i)
  · exact fun | 0 => ha | i+1 => .bvar (.refl hΔ (hρ i))
