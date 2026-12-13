import DomainSemantics.DefEq

/-! # Tokens

The finite pieces of information of the observation model
(`gluing-model/observations.tex`, Section 2), over the syntax of `Term.lean`.

* `Label` is the syntax a head records, one constructor per type former with
  a head; `Label.Equiv` compares labels componentwise up to judgemental
  equality.
* `Same` compares keys `(A, t)`: identical, or judgementally equal types and
  terms.
* `Token` has the atomic tokens (heads, acceptances, the projections `left`
  and `right`, rows, and the numerals `zero` and `succ`) together with `bot`
  and `join`. A token is `Atomic` if it is neither.
* `Token.WF` is well-formedness: every term is well typed where it is used,
  pairs and row outputs are atomic, and `bot` is never an argument of `join`.
  It is a separate judgement, not part of the type.
* `Below` is the order, given in cut-free form: a join is below a token when
  both parts are, an atomic token is below a join when it is below one part,
  and atomic tokens compare constructor by constructor. Reflexivity (on
  well-formed tokens) and transitivity are theorems (`Below.refl`,
  `Below.trans`), so on well-formed tokens it is the least preorder with
  these rules.

The main lemmas are primality of atomic tokens (`Below.atomic_join`) and
that a well-formed token is below `bot` only if it is `bot`
(`Below.eq_bot`), so `x ≡ bot` is the decidable `x = bot`. -/

namespace DomainSemantics
open Term

/-! ## Labels and keys -/

/-- The syntax a head token records: a type former with its components. The
universes have no label; they are told apart by what they accept. -/
inductive Label where
  | forallE (A B : Term)
  | sigma (A B : Term)
  | id (r : Bool) (A a b : Term)
  | unit (r : Bool)
  | nat

/-- A label is well formed when its components are well typed. -/
def Label.WF (Γ : List Term) : Label → Prop
  | .forallE A B | .sigma A B => (∃ u, Γ ⊢ A : .sort u) ∧ ∃ v, A::Γ ⊢ B : .sort v
  | .id _ A a b => (∃ u, Γ ⊢ A : .sort u) ∧ Γ ⊢ a : A ∧ Γ ⊢ b : A
  | .unit _ | .nat => True

/-- Labels are equivalent when they are identical, or have the same former
and judgementally equal components. -/
inductive Label.Equiv (Γ : List Term) : Label → Label → Prop where
  | refl : Label.WF Γ l → Label.Equiv Γ l l
  | forallE : Γ ⊢ A ≡ A' : .sort u → A::Γ ⊢ B ≡ B' : .sort v →
    Label.Equiv Γ (.forallE A B) (.forallE A' B')
  | sigma : Γ ⊢ A ≡ A' : .sort u → A::Γ ⊢ B ≡ B' : .sort v →
    Label.Equiv Γ (.sigma A B) (.sigma A' B')
  | id : Γ ⊢ A ≡ A' : .sort u → Γ ⊢ a ≡ a' : A → Γ ⊢ b ≡ b' : A →
    Label.Equiv Γ (.id r A a b) (.id r A' a' b')

/-- Keys `(A, t)` are the same when the types and the terms are judgementally
equal. -/
def Same (Γ : List Term) (A t B u : Term) : Prop :=
  Γ ⊢ t ≡ u : A ∧ ∃ s, Γ ⊢ A ≡ B : .sort s

section
variable {Γ : List Term}

theorem Same.refl (hΓ : ⊢ Γ) (ht : Γ ⊢ t : A) : Same Γ A t A t := ⟨ht, ht.isType hΓ⟩

theorem Same.symm : Same Γ A t B u → Same Γ B u A t
  | ⟨ht, _, hA⟩ => ⟨.defeqDF hA ht.symm, _, hA.symm⟩

theorem Same.trans : Same Γ A t B u → Same Γ B u C v → Same Γ A t C v
  | ⟨ht, _, hA⟩, ⟨hu, _, hB⟩ => ⟨ht.trans (.defeqDF hA.symm hu), _, .trans' hA hB⟩

theorem Label.Equiv.symm (hΓ : ⊢ Γ) : Label.Equiv Γ l l' → Label.Equiv Γ l' l
  | .refl h => .refl h
  | .forallE hA hB => .forallE hA.symm (IsDefEq.defeqDF_l hΓ hA hB.symm)
  | .sigma hA hB => .sigma hA.symm (IsDefEq.defeqDF_l hΓ hA hB.symm)
  | .id hA ha hb => .id hA.symm (.defeqDF hA ha.symm) (.defeqDF hA hb.symm)

theorem Label.Equiv.trans (hΓ : ⊢ Γ) :
    Label.Equiv Γ l₁ l₂ → Label.Equiv Γ l₂ l₃ → Label.Equiv Γ l₁ l₃
  | .refl _, h | h, .refl _ => h
  | .forallE hA hB, .forallE hA' hB' =>
    .forallE (.trans' hA hA') (.trans' hB (IsDefEq.defeqDF_l hΓ hA.symm hB'))
  | .sigma hA hB, .sigma hA' hB' =>
    .sigma (.trans' hA hA') (.trans' hB (IsDefEq.defeqDF_l hΓ hA.symm hB'))
  | .id hA ha hb, .id hA' ha' hb' =>
    .id (.trans' hA hA') (ha.trans (.defeqDF hA.symm ha'))
      (hb.trans (.defeqDF hA.symm hb'))

end

/-! ## Tokens -/

/-- Tokens: finite pieces of information about a value.

* `head l` is the head of a type with label `l`.
* `accept A t x` records that a type accepts `x` as a realizer of `t : A`.
* `left x` and `right x` observe the components of a pair.
* `row A t x y` says that a function, applied to the argument `t : A` with
  an input above `x`, outputs `y`.
* `zero` is the numeral zero, and `succ n x` is the successor of `n`, with
  `x` the information about `n`.
* `bot` is no information, and `join x y` the information of both. -/
inductive Token where
  | head (l : Label)
  | accept (A t : Term) (x : Token)
  | left (x : Token)
  | right (x : Token)
  | row (A t : Term) (x y : Token)
  | zero
  | succ (n : Term) (x : Token)
  | bot
  | join (x y : Token)

namespace Token

/-- A token is atomic if it is neither `bot` nor a join. -/
def Atomic : Token → Prop
  | bot | join .. => False
  | _ => True

instance : Decidable (x = bot) := by
  cases x <;> first | exact isTrue rfl | exact isFalse nofun

/-- The join that drops `bot`, used for compound tokens in formulas. -/
def sup : Token → Token → Token
  | bot, y => y
  | x, bot => x
  | x, y => join x y

/-- Well-formedness: every term is well typed where it is used, pairs and
row outputs are formed from atomic tokens, and joins have no `bot` part. -/
inductive WF (Γ : List Term) : Token → Prop where
  | head : l.WF Γ → WF Γ (head l)
  | accept : Γ ⊢ t : A → WF Γ x → WF Γ (accept A t x)
  | left : WF Γ x → x.Atomic → WF Γ (left x)
  | right : WF Γ x → x.Atomic → WF Γ (right x)
  | row : Γ ⊢ t : A → WF Γ x → WF Γ y → y.Atomic → WF Γ (row A t x y)
  | zero : WF Γ zero
  | succ : Γ ⊢ n : .nat → WF Γ x → WF Γ (succ n x)
  | bot : WF Γ bot
  | join : WF Γ x → WF Γ y → x ≠ bot → y ≠ bot → WF Γ (join x y)

end Token
open Token

/-! ## The order -/

/-- The order on tokens, in cut-free form (`observations.tex`, Definition 2.3).
Heads compare by label, keys up to `Same`, the contents of acceptances up to
equivalence, and rows contravariantly in the input. -/
inductive Below (Γ : List Term) : Token → Token → Prop where
  | bot : Below Γ .bot y
  | join : Below Γ x z → Below Γ y z → Below Γ (.join x y) z
  | inl : Below Γ x y → Below Γ x (.join y z)
  | inr : Below Γ x z → Below Γ x (.join y z)
  | head : Label.Equiv Γ l l' → Below Γ (.head l) (.head l')
  | accept : Same Γ A t B u → Below Γ x x' → Below Γ x' x →
    Below Γ (.accept A t x) (.accept B u x')
  | left : Below Γ x y → Below Γ (.left x) (.left y)
  | right : Below Γ x y → Below Γ (.right x) (.right y)
  | row : Same Γ A t B u → Below Γ x' x → Below Γ y y' →
    Below Γ (.row A t x y) (.row B u x' y')
  | zero : Below Γ .zero .zero
  | succ : Same Γ .nat n .nat n' → Below Γ x x' → Below Γ (.succ n x) (.succ n' x')

/-- Equivalence of tokens: below each other. -/
def Token.Equiv (Γ : List Term) (x y : Token) : Prop := Below Γ x y ∧ Below Γ y x

namespace Below
variable {Γ : List Term}

theorem refl (hΓ : ⊢ Γ) (hx : x.WF Γ) : Below Γ x x := by
  induction hx with
  | head h => exact .head (.refl h)
  | accept ht _ ih => exact .accept (.refl hΓ ht) ih ih
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
  | row ht _ _ _ ih₁ ih₂ => exact .row (.refl hΓ ht) ih₁ ih₂
  | zero => exact .zero
  | succ hn _ ih => exact .succ (.refl hΓ hn) ih
  | bot => exact .bot
  | join _ _ _ _ ih₁ ih₂ => exact .join (.inl ih₁) (.inr ih₂)

theorem join_inv (h : Below Γ (.join x y) z) : Below Γ x z ∧ Below Γ y z := by
  generalize e : Token.join x y = w at h
  induction h with
  | join h₁ h₂ => cases e; exact ⟨h₁, h₂⟩
  | inl _ ih => have := ih e; exact ⟨.inl this.1, .inl this.2⟩
  | inr _ ih => have := ih e; exact ⟨.inr this.1, .inr this.2⟩
  | _ => cases e

/-- **Primality**: an atomic token below a join is below one of its parts. -/
theorem atomic_join (hx : x.Atomic) (h : Below Γ x (.join y z)) : Below Γ x y ∨ Below Γ x z := by
  cases h with
  | bot | join => cases hx
  | inl h => exact .inl h
  | inr h => exact .inr h

theorem bot_inv (h : Below Γ x .bot) : Below Γ x y := by
  generalize e : Token.bot = w at h
  induction h with
  | bot => exact .bot
  | join _ _ ih₁ ih₂ => exact .join (ih₁ e) (ih₂ e)
  | _ => cases e

/-- Transitivity, with precomposition carried along: the contravariant
positions (acceptance contents and row inputs) need the induction hypothesis
on the left as a map out of the middle token. -/
theorem trans_aux (hΓ : ⊢ Γ) (h : Below Γ x y) :
    (∀ {z}, Below Γ y z → Below Γ x z) ∧ (∀ {w}, Below Γ w x → Below Γ w y) := by
  induction h with
  | bot => exact ⟨fun _ => .bot, bot_inv⟩
  | @join x z' y h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun hz => .join (ih₁.1 hz) (ih₂.1 hz), fun hw => ?_⟩
    generalize e : Token.join x y = v at hw
    induction hw with
    | bot => exact .bot
    | join _ _ ih₁' ih₂' => exact .join (ih₁' e) (ih₂' e)
    | inl h => cases e; exact ih₁.2 h
    | inr h => cases e; exact ih₂.2 h
    | _ => cases e
  | inl _ ih => exact ⟨fun hz => ih.1 (join_inv hz).1, fun hw => .inl (ih.2 hw)⟩
  | inr _ ih => exact ⟨fun hz => ih.1 (join_inv hz).2, fun hw => .inr (ih.2 hw)⟩
  | @head l l' el =>
    constructor
    · intro z hz
      generalize e : Token.head l' = v at hz
      induction hz with
      | inl _ ih => exact .inl (ih e)
      | inr _ ih => exact .inr (ih e)
      | head el' => cases e; exact .head (el.trans hΓ el')
      | _ => cases e
    · intro w hw
      generalize e : Token.head l = v at hw
      induction hw with
      | bot => exact .bot
      | join _ _ ih₁ ih₂ => exact .join (ih₁ e) (ih₂ e)
      | head el' => cases e; exact .head (el'.trans hΓ el)
      | _ => cases e
  | @accept A t B u x x' s _ _ ih₁ ih₂ =>
    constructor
    · intro z hz
      generalize e : Token.accept B u x' = v at hz
      induction hz with
      | inl _ ih => exact .inl (ih e)
      | inr _ ih => exact .inr (ih e)
      | accept s' b₁ b₂ => cases e; exact .accept (s.trans s') (ih₁.1 b₁) (ih₂.2 b₂)
      | _ => cases e
    · intro w hw
      generalize e : Token.accept A t x = v at hw
      induction hw with
      | bot => exact .bot
      | join _ _ ih₁' ih₂' => exact .join (ih₁' e) (ih₂' e)
      | accept s' b₁ b₂ => cases e; exact .accept (s'.trans s) (ih₁.2 b₁) (ih₂.1 b₂)
      | _ => cases e
  | @left x y _ ih =>
    constructor
    · intro z hz
      generalize e : Token.left y = v at hz
      induction hz with
      | inl _ ih' => exact .inl (ih' e)
      | inr _ ih' => exact .inr (ih' e)
      | left b => cases e; exact .left (ih.1 b)
      | _ => cases e
    · intro w hw
      generalize e : Token.left x = v at hw
      induction hw with
      | bot => exact .bot
      | join _ _ ih₁ ih₂ => exact .join (ih₁ e) (ih₂ e)
      | left b => cases e; exact .left (ih.2 b)
      | _ => cases e
  | @right x y _ ih =>
    constructor
    · intro z hz
      generalize e : Token.right y = v at hz
      induction hz with
      | inl _ ih' => exact .inl (ih' e)
      | inr _ ih' => exact .inr (ih' e)
      | right b => cases e; exact .right (ih.1 b)
      | _ => cases e
    · intro w hw
      generalize e : Token.right x = v at hw
      induction hw with
      | bot => exact .bot
      | join _ _ ih₁ ih₂ => exact .join (ih₁ e) (ih₂ e)
      | right b => cases e; exact .right (ih.2 b)
      | _ => cases e
  | @row A t B u x' x y y' s _ _ ihi iho =>
    constructor
    · intro z hz
      generalize e : Token.row B u x' y' = v at hz
      induction hz with
      | inl _ ih => exact .inl (ih e)
      | inr _ ih => exact .inr (ih e)
      | row s' bi bo => cases e; exact .row (s.trans s') (ihi.2 bi) (iho.1 bo)
      | _ => cases e
    · intro w hw
      generalize e : Token.row A t x y = v at hw
      induction hw with
      | bot => exact .bot
      | join _ _ ih₁ ih₂ => exact .join (ih₁ e) (ih₂ e)
      | row s' bi bo => cases e; exact .row (s'.trans s) (ihi.1 bi) (iho.2 bo)
      | _ => cases e
  | zero =>
    constructor
    · intro z hz; exact hz
    · intro w hw; exact hw
  | @succ n n' x x' s _ ih =>
    constructor
    · intro z hz
      generalize e : Token.succ n' x' = v at hz
      induction hz with
      | inl _ ih' => exact .inl (ih' e)
      | inr _ ih' => exact .inr (ih' e)
      | succ s' b => cases e; exact .succ (s.trans s') (ih.1 b)
      | _ => cases e
    · intro w hw
      generalize e : Token.succ n x = v at hw
      induction hw with
      | bot => exact .bot
      | join _ _ ih₁ ih₂ => exact .join (ih₁ e) (ih₂ e)
      | succ s' b => cases e; exact .succ (s'.trans s) (ih.2 b)
      | _ => cases e

theorem trans (hΓ : ⊢ Γ) (h₁ : Below Γ x y) (h₂ : Below Γ y z) : Below Γ x z :=
  (trans_aux hΓ h₁).1 h₂

end Below

/-- A well-formed token is below `bot` only if it is `bot`. -/
theorem Token.WF.eq_bot {Γ : List Term} {x : Token} (hx : x.WF Γ) (h : Below Γ x .bot) :
    x = .bot := by
  induction hx with
  | bot => rfl
  | join _ _ ha _ iha =>
    cases h with | join h _
    exact absurd (iha h) ha
  | _ => cases h

theorem Token.WF.equiv_bot {Γ : List Term} {x : Token} (hx : x.WF Γ) :
    Token.Equiv Γ x .bot ↔ x = .bot :=
  ⟨fun h => hx.eq_bot h.1, fun h => by subst h; exact ⟨.bot, .bot⟩⟩


/-! ## Joins and equivalence -/

namespace Token
variable {Γ : List Term}

instance : DecidablePred Atomic := fun x => by
  cases x <;> first | exact isTrue trivial | exact isFalse id

theorem Atomic.ne_bot (h : x.Atomic) : x ≠ bot := by rintro rfl; exact h

theorem sup_bot_left : sup bot y = y := rfl

theorem sup_bot_right : sup x bot = x := by cases x <;> rfl

theorem sup_of_ne (hx : x ≠ bot) (hy : y ≠ bot) : sup x y = join x y := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem WF.sup (hx : x.WF Γ) (hy : y.WF Γ) : (Token.sup x y).WF Γ := by
  by_cases ex : x = Token.bot
  · subst ex; exact hy
  by_cases ey : y = Token.bot
  · subst ey; rw [sup_bot_right]; exact hx
  rw [sup_of_ne ex ey]; exact .join hx hy ex ey

theorem sup_eq_bot : sup x y = bot ↔ x = bot ∧ y = bot := by
  cases x <;> cases y <;> simp [sup]

theorem Equiv.refl (hΓ : ⊢ Γ) (hx : x.WF Γ) : Equiv Γ x x := ⟨.refl hΓ hx, .refl hΓ hx⟩

theorem Equiv.symm (h : Equiv Γ x y) : Equiv Γ y x := ⟨h.2, h.1⟩

theorem Equiv.trans (hΓ : ⊢ Γ) (h₁ : Equiv Γ x y) (h₂ : Equiv Γ y z) : Equiv Γ x z :=
  ⟨h₁.1.trans hΓ h₂.1, h₂.2.trans hΓ h₁.2⟩

end Token

namespace Below
variable {Γ : List Term}

theorem le_sup_left (hΓ : ⊢ Γ) (hx : x.WF Γ) : Below Γ x (Token.sup x y) := by
  by_cases ex : x = .bot
  · subst ex; exact .bot
  by_cases ey : y = .bot
  · subst ey; rw [Token.sup_bot_right]; exact .refl hΓ hx
  rw [Token.sup_of_ne ex ey]; exact .inl (.refl hΓ hx)

theorem le_sup_right (hΓ : ⊢ Γ) (hy : y.WF Γ) : Below Γ y (Token.sup x y) := by
  by_cases ex : x = .bot
  · subst ex; exact .refl hΓ hy
  by_cases ey : y = .bot
  · subst ey; exact .bot
  rw [Token.sup_of_ne ex ey]; exact .inr (.refl hΓ hy)

theorem sup_le (hx : Below Γ x z) (hy : Below Γ y z) : Below Γ (Token.sup x y) z := by
  by_cases ex : x = .bot
  · subst ex; exact hy
  by_cases ey : y = .bot
  · subst ey; rw [Token.sup_bot_right]; exact hx
  rw [Token.sup_of_ne ex ey]; exact .join hx hy

theorem atomic_join_iff (hx : x.Atomic) :
    Below Γ x (.join y z) ↔ Below Γ x y ∨ Below Γ x z :=
  ⟨atomic_join hx, fun | .inl h => .inl h | .inr h => .inr h⟩

end Below

/-! ## Compound projections and rows

`left`, `right` and the output of a row take atomic tokens. For a compound
token they are notation for the join over its components. -/

namespace Token
variable {Γ : List Term}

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

theorem lefts_eq_bot : lefts x = bot ↔ x = bot := by cases x <;> simp [lefts]
theorem rights_eq_bot : rights x = bot ↔ x = bot := by cases x <;> simp [rights]
theorem rows_eq_bot : rows A t w x = bot ↔ x = bot := by cases x <;> simp [rows]

theorem WF.lefts (h : x.WF Γ) : (Token.lefts x).WF Γ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ihx ihy =>
    exact .join ihx ihy (mt lefts_eq_bot.1 hx) (mt lefts_eq_bot.1 hy)
  | _ => refine .left ?_ trivial; constructor <;> assumption

theorem WF.rights (h : x.WF Γ) : (Token.rights x).WF Γ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ihx ihy =>
    exact .join ihx ihy (mt rights_eq_bot.1 hx) (mt rights_eq_bot.1 hy)
  | _ => refine .right ?_ trivial; constructor <;> assumption

theorem WF.rows (ht : Γ ⊢ t : A) (hw : w.WF Γ) (h : y.WF Γ) : (Token.rows A t w y).WF Γ := by
  induction h with
  | bot => exact .bot
  | join _ _ hx hy ihx ihy =>
    exact .join ihx ihy (mt rows_eq_bot.1 hx) (mt rows_eq_bot.1 hy)
  | _ => refine .row ht hw ?_ trivial; constructor <;> assumption

end Token

namespace Below
variable {Γ : List Term}

theorem lefts (h : Below Γ x y) : Below Γ (Token.lefts x) (Token.lefts y) := by
  induction h with
  | bot => exact .bot
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | _ => exact .left (by constructor <;> assumption)

theorem rights (h : Below Γ x y) : Below Γ (Token.rights x) (Token.rights y) := by
  induction h with
  | bot => exact .bot
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | _ => exact .right (by constructor <;> assumption)

/-- Rows are monotone in the output, and antitone in the input. -/
theorem rows (s : Same Γ A t B u) (hw : Below Γ w' w) (h : Below Γ y y') :
    Below Γ (Token.rows A t w y) (Token.rows B u w' y') := by
  induction h with
  | bot => exact .bot
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | _ => exact .row s hw (by constructor <;> assumption)

end Below

end DomainSemantics
