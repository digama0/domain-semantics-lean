import DomainSemantics.DefEq

/-! # Tokens

The finite pieces of information of the observation model
(`gluing-model/observations.tex`, Section 2), over the syntax of `Term.lean`.

* `Label` is the syntax a head records, one constructor per type former with
  a head, per constructor of `nat`, and for `refl`; `Label.Equiv` compares labels
  componentwise up to judgemental equality.
* `Same` compares keys `(A, t)`: judgementally equal types and terms.
* `Token` has the atomic tokens (heads, acceptances, the projections `left`
  and `right`, and rows) together with `bot` and `join`. A token is `Atomic`
  if it is neither. A numeral is a head (`zero` or `succ`) with its
  predecessor under `left`.
* `Token.WF` is well-formedness: every term is well typed where it is used,
  pairs and row outputs are atomic, and `bot` is never an argument of `join`.
  It is a separate judgement, not part of the type.
* `Token.LE` is the order, given in cut-free form: a join is below a token when
  both parts are, an atomic token is below a join when it is below one part,
  and atomic tokens compare constructor by constructor. It relates
  well-formed tokens only (`Token.LE.wf`), reflexivity on them and
  transitivity are theorems (`Token.LE.refl`, `Token.LE.trans`), so it is the
  least preorder on well-formed tokens with these rules.

The main lemmas are primality of atomic tokens (`Token.LE.atomic_join`) and
that a token is below `bot` only if it is `bot` (`Token.LE.eq_bot`), so
`x ≡ bot` is the decidable `x = bot`. -/

namespace DomainSemantics

variable {Γ : List Term}

/-! ## Labels and keys -/

/-- The syntax a head token records: a type former with its components, or a
constructor of `nat`, or `refl`. The universes have no label; they are told apart by
what they accept. -/
inductive Label where
  | forallE (A B : Term)
  | sigma (A B : Term)
  | id (r : Bool) (A a b : Term)
  | unit (r : Bool)
  | nat
  | zero
  | succ
  | refl

/-- A label is well formed when its components are well typed. -/
def Label.WF (Γ : List Term) : Label → Prop
  | .forallE A B | .sigma A B => (∃ u, Γ ⊢ A : .sort u) ∧ ∃ v, A::Γ ⊢ B : .sort v
  | .id _ A a b => (∃ u, Γ ⊢ A : .sort u) ∧ Γ ⊢ a : A ∧ Γ ⊢ b : A
  | .unit _ | .nat | .zero | .succ | .refl => True

/-- Labels are equivalent when they are the same well-formed label, or have the
same former and judgementally equal components. -/
inductive Label.Equiv (Γ : List Term) : Label → Label → Prop where
  | refl : l.WF Γ → Equiv Γ l l
  | forallE : Γ ⊢ A ≡ A' : .sort u → A::Γ ⊢ B ≡ B' : .sort v → A'::Γ ⊢ B ≡ B' : .sort v →
    Equiv Γ (.forallE A B) (.forallE A' B')
  | sigma : Γ ⊢ A ≡ A' : .sort u → A::Γ ⊢ B ≡ B' : .sort v → A'::Γ ⊢ B ≡ B' : .sort v →
    Equiv Γ (.sigma A B) (.sigma A' B')
  | id : Γ ⊢ A ≡ A' : .sort u → Γ ⊢ a ≡ a' : A → Γ ⊢ b ≡ b' : A →
    Equiv Γ (.id r A a b) (.id r A' a' b')

/-- Keys `(A, t)` are the same when the types and the terms are judgementally
equal. -/
def Same (Γ : List Term) (A t B u : Term) : Prop :=
  Γ ⊢ t ≡ u : A ∧ ∃ s, Γ ⊢ A ≡ B : .sort s

theorem Same.refl (hΓ : ⊢ Γ) (ht : Γ ⊢ t : A) : Same Γ A t A t := ⟨ht, ht.isType hΓ⟩

theorem Same.symm : Same Γ A t B u → Same Γ B u A t
  | ⟨ht, _, hA⟩ => ⟨.defeqDF hA ht.symm, _, hA.symm⟩

theorem Same.trans : Same Γ A t B u → Same Γ B u C v → Same Γ A t C v
  | ⟨ht, _, hA⟩, ⟨hu, _, hB⟩ => ⟨ht.trans (.defeqDF hA.symm hu), _, .trans' hA hB⟩

theorem Label.Equiv.symm : Equiv Γ l l' → Equiv Γ l' l
  | .refl h => .refl h
  | .forallE hA hB hB' => .forallE hA.symm hB'.symm hB.symm
  | .sigma hA hB hB' => .sigma hA.symm hB'.symm hB.symm
  | .id hA ha hb => .id hA.symm (.defeqDF hA ha.symm) (.defeqDF hA hb.symm)

theorem Label.Equiv.wf : Equiv Γ l l' → l.WF Γ ∧ l'.WF Γ
  | .refl h => ⟨h, h⟩
  | .forallE hA hB hB' | .sigma hA hB hB' =>
    ⟨⟨⟨_, hA.hasType.1⟩, _, hB.hasType.1⟩, ⟨_, hA.hasType.2⟩, _, hB'.hasType.2⟩
  | .id hA ha hb =>
    ⟨⟨⟨_, hA.hasType.1⟩, ha.hasType.1, hb.hasType.1⟩,
      ⟨_, hA.hasType.2⟩, .defeqDF hA ha.hasType.2, .defeqDF hA hb.hasType.2⟩

theorem Label.Equiv.trans (hΓ : ⊢ Γ) : Equiv Γ l₁ l₂ → Equiv Γ l₂ l₃ → Equiv Γ l₁ l₃
  | .refl _, h | h, .refl _ => h
  | .forallE hA hB₁ hB₁', .forallE hA' hB₂ hB₂' =>
    .forallE (.trans' hA hA') (.trans' hB₁ (hA.symm.defeqDF_l hΓ hB₂))
      (.trans' (hA'.defeqDF_l hΓ hB₁') hB₂')
  | .sigma hA hB₁ hB₁', .sigma hA' hB₂ hB₂' =>
    .sigma (.trans' hA hA') (.trans' hB₁ (hA.symm.defeqDF_l hΓ hB₂))
      (.trans' (hA'.defeqDF_l hΓ hB₁') hB₂')
  | .id hA ha hb, .id hA' ha' hb' =>
    .id (.trans' hA hA') (ha.trans (.defeqDF hA.symm ha')) (hb.trans (.defeqDF hA.symm hb'))

/-! ## Tokens -/

/-- Tokens: finite pieces of information about a value.

* `head l` is the head of a type, or of a numeral, with label `l`.
* `accept A t x` records that a type accepts `x` as a realizer of `t : A`.
* `left x` and `right x` observe the components of a pair; `left x` also
  observes the predecessor of a successor.
* `row A t x y` says that a function, applied to the argument `t : A` with
  an input above `x`, outputs `y`.
* `bot` is no information, and `join x y` the information of both. -/
inductive Token where
  | head (l : Label)
  | accept (A t : Term) (x : Token)
  | left (x : Token)
  | right (x : Token)
  | row (A t : Term) (x y : Token)
  | bot
  | join (x y : Token)

namespace Token

/-- A token is atomic if it is neither `bot` nor a join. -/
def Atomic : Token → Prop
  | bot | join .. => False
  | _ => True

instance : DecidablePred Atomic := fun x => by
  cases x <;> first | exact isTrue trivial | exact isFalse id

instance : Decidable (x = bot) := by
  cases x <;> first | exact isTrue rfl | exact isFalse nofun

theorem Atomic.ne_bot (h : x.Atomic) : x ≠ bot := by rintro rfl; exact h

/-- The join that drops `bot`, used for compound tokens in formulas. -/
def sup : Token → Token → Token
  | bot, y => y
  | x, bot => x
  | x, y => join x y

theorem sup_bot_left : sup bot y = y := rfl

theorem sup_bot_right : sup x bot = x := by cases x <;> rfl

theorem sup_of_ne (hx : x ≠ bot) (hy : y ≠ bot) : sup x y = join x y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem sup_eq_bot : sup x y = bot ↔ x = bot ∧ y = bot := by
  cases x <;> cases y <;> simp [sup]

/-- Well-formedness: every term is well typed where it is used, pairs and
row outputs are formed from atomic tokens, and joins have no `bot` part. -/
inductive WF (Γ : List Term) : Token → Prop where
  | head : l.WF Γ → WF Γ (head l)
  | accept : Γ ⊢ t : A → WF Γ x → WF Γ (accept A t x)
  | left : WF Γ x → x.Atomic → WF Γ (left x)
  | right : WF Γ x → x.Atomic → WF Γ (right x)
  | row : Γ ⊢ t : A → WF Γ x → WF Γ y → y.Atomic → WF Γ (row A t x y)
  | bot : WF Γ bot
  | join : WF Γ x → WF Γ y → x ≠ bot → y ≠ bot → WF Γ (join x y)

theorem WF.sup (hx : x.WF Γ) (hy : y.WF Γ) : (Token.sup x y).WF Γ := by
  obtain rfl | ex := Decidable.em (x = .bot)
  · exact hy
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact sup_bot_right ▸ hx
  exact sup_of_ne ex ey ▸ .join hx hy ex ey

/-! ## The order -/

/-- The order on tokens, in cut-free form (`observations.tex`, Definition 2.3).
Heads compare by label, keys up to `Same`, the contents of acceptances up to
equivalence, and rows contravariantly in the input. It relates well-formed tokens
only (`LE.wf`): the constructors that form a token carry its side conditions. -/
inductive LE (Γ : List Term) : Token → Token → Prop where
  | bot : y.WF Γ → LE Γ bot y
  | join : LE Γ x z → LE Γ y z → x ≠ bot → y ≠ bot → LE Γ (join x y) z
  | inl : LE Γ x y → (Token.join y z).WF Γ → LE Γ x (join y z)
  | inr : LE Γ x z → (Token.join y z).WF Γ → LE Γ x (join y z)
  | head : Label.Equiv Γ l l' → LE Γ (head l) (head l')
  | accept : Same Γ A t B u → LE Γ x x' → LE Γ x' x → LE Γ (accept A t x) (accept B u x')
  | left : LE Γ x y → x.Atomic → y.Atomic → LE Γ (left x) (left y)
  | right : LE Γ x y → x.Atomic → y.Atomic → LE Γ (right x) (right y)
  | row : Same Γ A t B u → LE Γ x' x → LE Γ y y' → y.Atomic → y'.Atomic →
    LE Γ (row A t x y) (row B u x' y')

/-- Equivalence of tokens: below each other. -/
def Equiv (Γ : List Term) (x y : Token) : Prop := LE Γ x y ∧ LE Γ y x

namespace LE

theorem wf (h : LE Γ x y) : x.WF Γ ∧ y.WF Γ := by
  induction h with
  | bot hy => exact ⟨.bot, hy⟩
  | join _ _ hx hy ih₁ ih₂ => exact ⟨.join ih₁.1 ih₂.1 hx hy, ih₁.2⟩
  | inl _ hj ih | inr _ hj ih => exact ⟨ih.1, hj⟩
  | head el => exact ⟨.head el.wf.1, .head el.wf.2⟩
  | accept s _ _ ih => exact ⟨.accept s.1.hasType.1 ih.1, .accept s.symm.1.hasType.1 ih.2⟩
  | left _ hx hy ih => exact ⟨.left ih.1 hx, .left ih.2 hy⟩
  | right _ hx hy ih => exact ⟨.right ih.1 hx, .right ih.2 hy⟩
  | row s _ _ hy hy' ihi iho =>
    exact ⟨.row s.1.hasType.1 ihi.2 iho.1 hy, .row s.symm.1.hasType.1 ihi.1 iho.2 hy'⟩

theorem refl (hΓ : ⊢ Γ) (hx : x.WF Γ) : LE Γ x x := by
  induction hx with
  | head h => exact .head (.refl h)
  | accept ht _ ih => exact .accept (.refl hΓ ht) ih ih
  | left _ hx ih => exact .left ih hx hx
  | right _ hx ih => exact .right ih hx hx
  | row ht _ _ hy ih₁ ih₂ => exact .row (.refl hΓ ht) ih₁ ih₂ hy hy
  | bot => exact .bot .bot
  | join h₁ h₂ hx hy ih₁ ih₂ =>
    have hj := WF.join h₁ h₂ hx hy
    exact .join (.inl ih₁ hj) (.inr ih₂ hj) hx hy

theorem join_inv (h : LE Γ (.join x y) z) : LE Γ x z ∧ LE Γ y z := by
  generalize e : Token.join x y = w at h
  induction h with
  | join h₁ h₂ => cases e; exact ⟨h₁, h₂⟩
  | inl _ hj ih => obtain ⟨h₁, h₂⟩ := ih e; exact ⟨.inl h₁ hj, .inl h₂ hj⟩
  | inr _ hj ih => obtain ⟨h₁, h₂⟩ := ih e; exact ⟨.inr h₁ hj, .inr h₂ hj⟩
  | _ => cases e

/-- **Primality**: an atomic token below a join is below one of its parts. -/
theorem atomic_join (hx : x.Atomic) (h : LE Γ x (.join y z)) : LE Γ x y ∨ LE Γ x z := by
  cases h with
  | bot | join => cases hx
  | inl h => exact .inl h
  | inr h => exact .inr h

theorem atomic_join_iff (hx : x.Atomic) (hj : (Token.join y z).WF Γ) :
    LE Γ x (.join y z) ↔ LE Γ x y ∨ LE Γ x z :=
  ⟨atomic_join hx, (·.elim (.inl · hj) (.inr · hj))⟩

/-- A token is below `bot` only if it is `bot`. -/
theorem eq_bot (h : LE Γ x .bot) : x = .bot := by
  generalize e : Token.bot = b at h ⊢
  induction h with
  | bot => exact e
  | join _ _ hx _ ih => subst e; cases hx (ih rfl)
  | _ => cases e

theorem bot_inv (h : LE Γ x .bot) (hy : y.WF Γ) : LE Γ x y := h.eq_bot ▸ .bot hy

/-- To map the tokens above an atomic token, it suffices to map the atomic ones. -/
theorem of_atomic_right (hy : y.Atomic) (H : ∀ {z}, z.Atomic → LE Γ y z → LE Γ x z)
    (h : LE Γ y z) : LE Γ x z := by
  induction z with
  | join _ _ ih₁ ih₂ =>
    have hj := h.wf.2
    obtain h | h := atomic_join hy h; exacts [.inl (ih₁ h) hj, .inr (ih₂ h) hj]
  | bot => cases h <;> cases hy
  | _ => exact H trivial h

/-- To map the tokens below a token, it suffices to map the atomic ones. -/
theorem of_atomic_left (hy : y.WF Γ) (H : ∀ {w}, w.Atomic → LE Γ w x → LE Γ w y)
    (h : LE Γ w x) : LE Γ w y := by
  induction w with
  | bot => exact .bot hy
  | join _ _ ih₁ ih₂ =>
    let .join _ _ hx hy := h.wf.1
    exact .join (ih₁ (join_inv h).1) (ih₂ (join_inv h).2) hx hy
  | _ => exact H trivial h

/-- Transitivity, with precomposition carried along: the contravariant
positions (acceptance contents and row inputs) need the induction hypothesis
on the left as a map out of the middle token. -/
theorem trans_aux (hΓ : ⊢ Γ) (h : LE Γ x y) :
    (∀ {z}, LE Γ y z → LE Γ x z) ∧ ∀ {w}, LE Γ w x → LE Γ w y := by
  induction h with
  | bot hy => exact ⟨fun hz => .bot hz.wf.2, (bot_inv · hy)⟩
  | join h₁ _ hx hy ih₁ ih₂ =>
    refine ⟨fun hz => .join (ih₁.1 hz) (ih₂.1 hz) hx hy, of_atomic_left h₁.wf.2 ?_⟩
    intro _ ha h
    cases h with | inl h => exact ih₁.2 h | inr h => exact ih₂.2 h | _ => cases ha
  | inl _ hj ih => exact ⟨fun hz => ih.1 (join_inv hz).1, fun hw => .inl (ih.2 hw) hj⟩
  | inr _ hj ih => exact ⟨fun hz => ih.1 (join_inv hz).2, fun hw => .inr (ih.2 hw) hj⟩
  | head el =>
    refine ⟨of_atomic_right trivial ?_, of_atomic_left (.head el.wf.2) ?_⟩
    · exact fun ha (.head el') => .head (el.trans hΓ el')
    · exact fun ha (.head el') => .head (el'.trans hΓ el)
  | accept s b₁ b₂ ih₁ ih₂ =>
    refine ⟨of_atomic_right trivial ?_, of_atomic_left (LE.accept s b₁ b₂).wf.2 ?_⟩
    · exact fun ha (.accept s' b₁ b₂) => .accept (s.trans s') (ih₁.1 b₁) (ih₂.2 b₂)
    · exact fun ha (.accept s' b₁ b₂) => .accept (s'.trans s) (ih₁.2 b₁) (ih₂.1 b₂)
  | left b hx hy ih =>
    refine ⟨of_atomic_right trivial ?_, of_atomic_left (LE.left b hx hy).wf.2 ?_⟩
    · exact fun ha (.left b _ hz) => .left (ih.1 b) hx hz
    · exact fun ha (.left b hw _) => .left (ih.2 b) hw hy
  | right b hx hy ih =>
    refine ⟨of_atomic_right trivial ?_, of_atomic_left (LE.right b hx hy).wf.2 ?_⟩
    · exact fun ha (.right b _ hz) => .right (ih.1 b) hx hz
    · exact fun ha (.right b hw _) => .right (ih.2 b) hw hy
  | row s bi bo hy hy' ihi iho =>
    refine ⟨of_atomic_right trivial ?_, of_atomic_left (LE.row s bi bo hy hy').wf.2 ?_⟩
    · exact fun ha (.row s' bi bo _ hz) => .row (s.trans s') (ihi.2 bi) (iho.1 bo) hy hz
    · exact fun ha (.row s' bi bo hw _) => .row (s'.trans s) (ihi.1 bi) (iho.2 bo) hw hy'

theorem trans (hΓ : ⊢ Γ) (h₁ : LE Γ x y) (h₂ : LE Γ y z) : LE Γ x z := (trans_aux hΓ h₁).1 h₂

theorem le_sup_left (hΓ : ⊢ Γ) (hx : x.WF Γ) (hy : y.WF Γ) : LE Γ x (sup x y) := by
  obtain rfl | ex := Decidable.em (x = .bot)
  · exact .bot hy
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact sup_bot_right ▸ .refl hΓ hx
  exact sup_of_ne ex ey ▸ .inl (.refl hΓ hx) (.join hx hy ex ey)

theorem le_sup_right (hΓ : ⊢ Γ) (hx : x.WF Γ) (hy : y.WF Γ) : LE Γ y (sup x y) := by
  obtain rfl | ex := Decidable.em (x = .bot)
  · exact .refl hΓ hy
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact .bot (sup_bot_right ▸ hx)
  exact sup_of_ne ex ey ▸ .inr (.refl hΓ hy) (.join hx hy ex ey)

theorem sup_le (hx : LE Γ x z) (hy : LE Γ y z) : LE Γ (sup x y) z := by
  obtain rfl | ex := Decidable.em (x = .bot)
  · exact hy
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact sup_bot_right ▸ hx
  exact sup_of_ne ex ey ▸ .join hx hy ex ey

end LE

theorem equiv_bot : Equiv Γ x .bot ↔ x = .bot :=
  ⟨fun h => h.1.eq_bot, by rintro rfl; exact ⟨.bot .bot, .bot .bot⟩⟩

theorem Equiv.refl (hΓ : ⊢ Γ) (hx : x.WF Γ) : Equiv Γ x x := ⟨.refl hΓ hx, .refl hΓ hx⟩

theorem Equiv.symm (h : Equiv Γ x y) : Equiv Γ y x := ⟨h.2, h.1⟩

theorem Equiv.trans (hΓ : ⊢ Γ) (h₁ : Equiv Γ x y) (h₂ : Equiv Γ y z) : Equiv Γ x z :=
  ⟨h₁.1.trans hΓ h₂.1, h₂.2.trans hΓ h₁.2⟩

/-! ## Compound projections and rows

`left`, `right` and the output of a row take atomic tokens. For a compound
token they are notation for the join over its components. -/

/-- `left` on each component. -/
def lefts : Token → Token
  | bot => bot
  | join x y => join (lefts x) (lefts y)
  | x => left x

/-- `right` on each component. -/
def rights : Token → Token
  | bot => bot
  | join x y => join (rights x) (rights y)
  | x => right x

/-- The group of rows with argument `t : A`, input `w`, and the components of
`y` as outputs. -/
def rows (A t : Term) (w : Token) : Token → Token
  | bot => bot
  | join x y => join (rows A t w x) (rows A t w y)
  | y => row A t w y

theorem rows_of_atomic (h : y.Atomic) : rows A t w y = row A t w y := by
  cases y <;> first | rfl | cases h

theorem lefts_of_atomic (h : x.Atomic) : lefts x = left x := by
  cases x <;> first | rfl | cases h

theorem rights_of_atomic (h : x.Atomic) : rights x = right x := by
  cases x <;> first | rfl | cases h

theorem lefts_eq_bot : lefts x = bot ↔ x = bot := by cases x <;> simp [lefts]

theorem rights_eq_bot : rights x = bot ↔ x = bot := by cases x <;> simp [rights]

theorem rows_eq_bot : rows A t w x = bot ↔ x = bot := by cases x <;> simp [rows]

theorem WF.lefts (h : x.WF Γ) : (Token.lefts x).WF Γ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ihx ihy => exact .join ihx ihy (mt lefts_eq_bot.1 hx) (mt lefts_eq_bot.1 hy)
  | _ => refine .left ?_ trivial; constructor <;> assumption

theorem WF.rights (h : x.WF Γ) : (Token.rights x).WF Γ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ihx ihy => exact .join ihx ihy (mt rights_eq_bot.1 hx) (mt rights_eq_bot.1 hy)
  | _ => refine .right ?_ trivial; constructor <;> assumption

theorem WF.rows (ht : Γ ⊢ t : A) (hw : w.WF Γ) (h : y.WF Γ) : (Token.rows A t w y).WF Γ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ihx ihy => exact .join ihx ihy (mt rows_eq_bot.1 hx) (mt rows_eq_bot.1 hy)
  | _ => refine .row ht hw ?_ trivial; constructor <;> assumption

theorem WF.rows_inv (h : (Token.rows A t w y).WF Γ) (hy : y ≠ .bot) :
    Γ ⊢ t : A ∧ w.WF Γ ∧ y.WF Γ := by
  induction y with
  | bot => cases hy rfl
  | join x y ih₁ ih₂ =>
    let .join h₁ h₂ e₁ e₂ := h
    have ⟨ht, hw, hx⟩ := ih₁ h₁ fun hx => e₁ (rows_eq_bot.2 hx)
    have ⟨_, _, hy'⟩ := ih₂ h₂ fun hy => e₂ (rows_eq_bot.2 hy)
    exact ⟨ht, hw, .join hx hy' (fun hx => e₁ (rows_eq_bot.2 hx)) fun hy => e₂ (rows_eq_bot.2 hy)⟩
  | _ => let .row ht hw hy _ := h; exact ⟨ht, hw, hy⟩

theorem LE.lefts (h : LE Γ x y) : LE Γ (Token.lefts x) (Token.lefts y) := by
  induction h with
  | bot hy => exact .bot hy.lefts
  | join _ _ hx hy ih₁ ih₂ => exact .join ih₁ ih₂ (mt lefts_eq_bot.1 hx) (mt lefts_eq_bot.1 hy)
  | inl _ hj ih => exact .inl ih hj.lefts
  | inr _ hj ih => exact .inr ih hj.lefts
  | _ => exact .left (by constructor <;> assumption) trivial trivial

theorem LE.rights (h : LE Γ x y) : LE Γ (Token.rights x) (Token.rights y) := by
  induction h with
  | bot hy => exact .bot hy.rights
  | join _ _ hx hy ih₁ ih₂ => exact .join ih₁ ih₂ (mt rights_eq_bot.1 hx) (mt rights_eq_bot.1 hy)
  | inl _ hj ih => exact .inl ih hj.rights
  | inr _ hj ih => exact .inr ih hj.rights
  | _ => exact .right (by constructor <;> assumption) trivial trivial

/-- Rows are monotone in the output, and antitone in the input. -/
theorem LE.rows (s : Same Γ A t B u) (hw : LE Γ w' w) (h : LE Γ y y') :
    LE Γ (Token.rows A t w y) (Token.rows B u w' y') := by
  have hu := s.symm.1.hasType.1
  have hw' := hw.wf.1
  induction h with
  | bot hy => exact .bot (WF.rows hu hw' hy)
  | join _ _ hx hy ih₁ ih₂ => exact .join ih₁ ih₂ (mt rows_eq_bot.1 hx) (mt rows_eq_bot.1 hy)
  | inl _ hj ih => exact .inl ih (WF.rows hu hw' hj)
  | inr _ hj ih => exact .inr ih (WF.rows hu hw' hj)
  | _ => exact .row s hw (by constructor <;> assumption) trivial trivial

/-- A row below a batch of rows has the batch's argument, a larger input and an output below
the batch's outputs. -/
theorem LE.row_rows (h : LE Γ (.row D t w y) (Token.rows A u w₀ v)) :
    Same Γ D t A u ∧ LE Γ w₀ w ∧ LE Γ y v := by
  induction v with
  | bot => cases h
  | join v₁ v₂ ih₁ ih₂ =>
    have ⟨_, _, hv⟩ := h.wf.2.rows_inv nofun
    obtain h | h := h.atomic_join (by trivial)
    · have ⟨s, hw, hy⟩ := ih₁ h; exact ⟨s, hw, .inl hy hv⟩
    · have ⟨s, hw, hy⟩ := ih₂ h; exact ⟨s, hw, .inr hy hv⟩
  | _ => let .row s hw hy _ _ := h; exact ⟨s, hw, hy⟩

/-- An atomic token below a batch of rows is a row. -/
theorem LE.row_of_rows (h : LE Γ x (Token.rows A u w v)) (hx : x.Atomic) :
    ∃ D t w' y, x = .row D t w' y := by
  induction v with
  | bot => cases hx.ne_bot h.eq_bot
  | join v₁ v₂ ih₁ ih₂ => exact (h.atomic_join hx).elim ih₁ ih₂
  | _ => cases h <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hx

/-- An atomic token below a `sup` is below one of its parts. -/
theorem LE.atomic_sup (hx : x.Atomic) (h : LE Γ x (sup y z)) : LE Γ x y ∨ LE Γ x z := by
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact .inr h
  obtain rfl | ez := Decidable.em (z = .bot)
  · exact .inl (sup_bot_right (x := y) ▸ h :)
  exact (sup_of_ne ey ez ▸ h).atomic_join hx

theorem LE.left_lefts (h : LE Γ (.left x) (Token.lefts w)) (hw : w.WF Γ) : LE Γ x w := by
  induction w with
  | bot => cases h.eq_bot
  | join w₁ w₂ ih₁ ih₂ =>
    let .join hw₁ hw₂ _ _ := hw
    obtain h | h := h.atomic_join (by trivial)
    · exact .inl (ih₁ h hw₁) hw
    · exact .inr (ih₂ h hw₂) hw
  | _ => let .left h _ _ := h; exact h

theorem LE.right_rights (h : LE Γ (.right x) (Token.rights w)) (hw : w.WF Γ) : LE Γ x w := by
  induction w with
  | bot => cases h.eq_bot
  | join w₁ w₂ ih₁ ih₂ =>
    let .join hw₁ hw₂ _ _ := hw
    obtain h | h := h.atomic_join (by trivial)
    · exact .inl (ih₁ h hw₁) hw
    · exact .inr (ih₂ h hw₂) hw
  | _ => let .right h _ _ := h; exact h

theorem LE.left_rights (h : LE Γ (.left x) (Token.rights v)) : False := by
  induction v with
  | bot => cases h.eq_bot
  | join _ _ ih₁ ih₂ => exact (h.atomic_join (by trivial)).elim ih₁ ih₂
  | _ => cases h

theorem LE.right_lefts (h : LE Γ (.right x) (Token.lefts v)) : False := by
  induction v with
  | bot => cases h.eq_bot
  | join _ _ ih₁ ih₂ => exact (h.atomic_join (by trivial)).elim ih₁ ih₂
  | _ => cases h

/-! ## Realizers -/

/-- `HasType Γ t A x T`: the token `x` realizes `t : A` in the type `T`, that is, `x` is
equivalent to a join of tokens that `T` accepts at the key `(A, t)` (`observations.tex`,
Definition 3.1, in the ideal generated by `T`). -/
inductive HasType (Γ : List Term) (t A : Term) : Token → Token → Prop where
  | bot : HasType Γ t A bot T
  | accept : LE Γ (accept A t x) T → HasType Γ t A x T
  | join : HasType Γ t A x T → HasType Γ t A y T → x ≠ bot → y ≠ bot →
    HasType Γ t A (join x y) T
  | equiv : HasType Γ t A x T → LE Γ x y → LE Γ y x → HasType Γ t A y T

theorem HasType.sup (hx : HasType Γ t A x T) (hy : HasType Γ t A y T) :
    HasType Γ t A (Token.sup x y) T := by
  obtain rfl | ex := Decidable.em (x = .bot)
  · exact hy
  obtain rfl | ey := Decidable.em (y = .bot)
  · exact sup_bot_right ▸ hx
  exact sup_of_ne ex ey ▸ .join hx hy ex ey

/-- A realizer is well formed. -/
theorem HasType.wf : HasType Γ t A x T → x.WF Γ
  | .bot => .bot
  | .accept h => let .accept _ hx := h.wf.1; hx
  | .join hx hy ex ey => .join hx.wf hy.wf ex ey
  | .equiv _ h _ => h.wf.2

/-- Realizing is monotone in the type. -/
theorem HasType.mono (hΓ : ⊢ Γ) (hT : LE Γ T T') (h : HasType Γ t A x T) :
    HasType Γ t A x T' := by
  induction h with
  | bot => exact .bot
  | accept h => exact .accept (h.trans hΓ hT)
  | join _ _ ex ey ih₁ ih₂ => exact .join (ih₁ hT) (ih₂ hT) ex ey
  | equiv _ h₁ h₂ ih => exact .equiv (ih hT) h₁ h₂

/-- Realizing moves along `Same` keys. -/
theorem HasType.move (hΓ : ⊢ Γ) (s : Same Γ B u A t) (h : HasType Γ t A x T) :
    HasType Γ u B x T := by
  induction h with
  | bot => exact .bot
  | join _ _ ex ey ih₁ ih₂ => exact .join ih₁ ih₂ ex ey
  | equiv _ h₁ h₂ ih => exact .equiv ih h₁ h₂
  | accept h
  let .accept _ hx := h.wf.1
  exact .accept ((LE.accept s (.refl hΓ hx) (.refl hΓ hx)).trans hΓ h)

/-- Every atomic token below a realizer is below an accepted token that is below the
realizer. -/
theorem HasType.atom (hΓ : ⊢ Γ) (hx : HasType Γ t A x T) (ha : a.Atomic) (h : LE Γ a x) :
    ∃ v, LE Γ (.accept A t v) T ∧ LE Γ a v ∧ LE Γ v x := by
  induction hx with
  | bot => cases ha.ne_bot h.eq_bot
  | accept hv => exact ⟨_, hv, h, .refl hΓ (let .accept _ hx := hv.wf.1; hx)⟩
  | join hx hy ex ey ih₁ ih₂ =>
    have hj := WF.join hx.wf hy.wf ex ey
    obtain h | h := h.atomic_join ha
    · let ⟨v, hv, hav, hvx⟩ := ih₁ h; exact ⟨v, hv, hav, .inl hvx hj⟩
    · let ⟨v, hv, hav, hvy⟩ := ih₂ h; exact ⟨v, hv, hav, .inr hvy hj⟩
  | equiv _ hxy hyx ih =>
    let ⟨v, hv, hav, hvx⟩ := ih (h.trans hΓ hyx)
    exact ⟨v, hv, hav, hvx.trans hΓ hxy⟩

/-- An atomic realizer is accepted. -/
theorem HasType.accept_of_atomic (hΓ : ⊢ Γ) (ha : x.Atomic) (hx : HasType Γ t A x T) :
    LE Γ (.accept A t x) T :=
  let ⟨_, hv, hxv, hvx⟩ := hx.atom hΓ ha (.refl hΓ hx.wf)
  let .accept ht _ := hv.wf.1
  (LE.accept (.refl hΓ ht) hxv hvx).trans hΓ hv
