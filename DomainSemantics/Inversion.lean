import DomainSemantics.Sound
import DomainSemantics.Regular

/-! # Inversion from soundness

Injectivity of the type formers and no confusion between them, from soundness. A probe is an
observation of one side at the identity substitution and the `⊥` valuation, which is admissible
for free (`Adm.bot`); soundness moves it to the other side, and the clause that observes it
there reads the wanted equations back (`Label.Equiv`), or does not exist. The probe is the head
of a former; the universes have no head, so `sort_inv` probes with a code that `Prop` rejects. -/

namespace DomainSemantics

open Token

/-- The identity substitution with the `⊥` valuation is admissible. -/
theorem Adm.bot (hΓ : ⊢ Γ) : Adm Γ Γ .id .id fun _ => .bot :=
  ⟨hΓ, .id hΓ, fun _ => .bot, fun _ => ⟨.bot, .bot, .bot, .bot⟩⟩

/-- Soundness at the identity substitution and the `⊥` valuation. -/
theorem IsDefEq.probe (hΓ : ⊢ Γ) (H : Γ ⊢ e ≡ e' : V) :
    Interp Γ .id (fun _ => .bot) e x ↔ Interp Γ .id (fun _ => .bot) e' x :=
  (H.sound hΓ).eq (.bot hΓ)

namespace Interp

theorem forallE_head (hA : Γ ⊢ A : .sort u) (hB : A::Γ ⊢ B : .sort v) :
    Interp Γ .id ρ (.forallE A B) (.head (.forallE A B)) :=
  .forallE (by simp only [subst_id, Subst.lift_id]; exact .refl ⟨⟨_, hA⟩, _, hB⟩)

theorem sigma_head (hA : Γ ⊢ A : .sort u) (hB : A::Γ ⊢ B : .sort v) :
    Interp Γ .id ρ (.sigma A B) (.head (.sigma A B)) :=
  .sigma (by simp only [subst_id, Subst.lift_id]; exact .refl ⟨⟨_, hA⟩, _, hB⟩)

theorem id_head (hA : Γ ⊢ A : .sort u) (ha : Γ ⊢ a : A) (hb : Γ ⊢ b : A) :
    Interp Γ .id ρ (.id r A a b) (.head (.id r A a b)) :=
  .id (by simp only [subst_id]; exact .refl ⟨⟨_, hA⟩, ha, hb⟩)

theorem forallE_head_inv (h : Interp Γ .id ρ (.forallE A B) (.head l)) :
    Label.Equiv Γ l (.forallE A B) := by
  cases h with | forallE el => simpa only [subst_id, Subst.lift_id] using el

theorem sigma_head_inv (h : Interp Γ .id ρ (.sigma A B) (.head l)) :
    Label.Equiv Γ l (.sigma A B) := by
  cases h with | sigma el => simpa only [subst_id, Subst.lift_id] using el

theorem id_head_inv (h : Interp Γ .id ρ (.id r A a b) (.head l)) :
    Label.Equiv Γ l (.id r A a b) := by
  cases h with | id el => simpa only [subst_id] using el

end Interp

/-! ## Injectivity -/

/-- **Π-injectivity.** -/
theorem forallE_inv (hΓ : ⊢ Γ) (H : Γ ⊢ .forallE A₀ B₀ ≡ .forallE A₁ B₁ : .sort s) :
    ∃ u v, Γ ⊢ A₀ ≡ A₁ : .sort u ∧ A₀ :: Γ ⊢ B₀ ≡ B₁ : .sort v := by
  have ⟨_, hA₀⟩ := H.forallE_dom
  have ⟨_, hB₀⟩ := H.forallE_cod
  match ((H.probe hΓ).1 (.forallE_head hA₀ hB₀)).forallE_head_inv with
  | .refl hw => let ⟨⟨_, hA⟩, _, hB⟩ := hw; exact ⟨_, _, hA, hB⟩
  | .forallE hA hB _ => exact ⟨_, _, hA, hB⟩

theorem sigma_inv (hΓ : ⊢ Γ) (H : Γ ⊢ .sigma A₀ B₀ ≡ .sigma A₁ B₁ : .sort s) :
    ∃ u v, Γ ⊢ A₀ ≡ A₁ : .sort u ∧ A₀ :: Γ ⊢ B₀ ≡ B₁ : .sort v := by
  have ⟨_, hA₀⟩ := H.sigma_dom
  have ⟨_, hB₀⟩ := H.sigma_cod
  match ((H.probe hΓ).1 (.sigma_head hA₀ hB₀)).sigma_head_inv with
  | .refl hw => let ⟨⟨_, hA⟩, _, hB⟩ := hw; exact ⟨_, _, hA, hB⟩
  | .sigma hA hB _ => exact ⟨_, _, hA, hB⟩

theorem id_inv (hΓ : ⊢ Γ) (H : Γ ⊢ .id r A₀ a₀ b₀ ≡ .id r A₁ a₁ b₁ : .sort r) :
    ∃ u, Γ ⊢ A₀ ≡ A₁ : .sort u ∧ Γ ⊢ a₀ ≡ a₁ : A₀ ∧ Γ ⊢ b₀ ≡ b₁ : A₀ := by
  have ⟨⟨_, hA₀⟩, ha₀, hb₀⟩ := H.id_dom
  match ((H.probe hΓ).1 (.id_head hA₀ ha₀ hb₀)).id_head_inv with
  | .refl hw => let ⟨⟨_, hA⟩, ha, hb⟩ := hw; exact ⟨_, hA, ha, hb⟩
  | .id hA ha hb => exact ⟨_, hA, ha, hb⟩

/-- Two definitionally equal identity types are in the same sort. -/
theorem id_rel_inv (hΓ : ⊢ Γ) (H : Γ ⊢ .id r A₀ a₀ b₀ ≡ .id r' A₁ a₁ b₁ : .sort s) : r = r' := by
  have ⟨⟨_, hA₀⟩, ha₀, hb₀⟩ := H.id_dom
  cases ((H.probe hΓ).1 (.id_head hA₀ ha₀ hb₀)).id_head_inv <;> rfl

/-- Two definitionally equal sorts are the same sort: `Type` observes a code accepting an
acceptance, and `Prop` does not. -/
theorem sort_inv (hΓ : ⊢ Γ) (H : Γ ⊢ .sort u ≡ .sort v : V) : u = v := by
  have hy : (Token.accept .nat .zero (.head .zero)).WF Γ := .accept .zero (.head trivial)
  have hT : Interp Γ .id (fun _ => .bot) .type (.accept .type .nat _) := .type (.refl hΓ .nat) hy
  cases u <;> cases v
  · rfl
  · cases (H.probe hΓ).2 hT with | prop _ _ hn => cases hn
  · cases (H.probe hΓ).1 hT with | prop _ _ hn => cases hn
  · rfl

/-! ## No confusion

A head of one former is not observed by another former. -/

theorem sort_forallE_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sort u ≡ .forallE A₁ B₁ : .sort s := fun H => by
  have ⟨_, hA⟩ := H.symm.forallE_dom
  have ⟨_, hB⟩ := H.symm.forallE_cod
  cases (H.probe hΓ).2 (.forallE_head hA hB)

theorem sort_sigma_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sort u ≡ .sigma A₁ B₁ : .sort s := fun H => by
  have ⟨_, hA⟩ := H.symm.sigma_dom
  have ⟨_, hB⟩ := H.symm.sigma_cod
  cases (H.probe hΓ).2 (.sigma_head hA hB)

theorem sort_nat_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sort u ≡ .nat : .sort s := fun H => by
  cases (H.probe hΓ).2 (.nat (.refl trivial))

theorem sort_unit_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sort u ≡ .unit r : .sort s := fun H => by
  cases (H.probe hΓ).2 (.unit (.refl trivial))

theorem sort_id_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sort u ≡ .id r A a b : .sort s := fun H => by
  have ⟨⟨_, hA⟩, ha, hb⟩ := H.symm.id_dom
  cases (H.probe hΓ).2 (.id_head hA ha hb)

theorem forallE_nat_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .forallE A₀ B₀ ≡ .nat : .sort s := fun H => by
  have ⟨_, hA⟩ := H.forallE_dom
  have ⟨_, hB⟩ := H.forallE_cod
  cases (H.probe hΓ).1 (.forallE_head hA hB) with | nat el => cases el

theorem forallE_unit_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .forallE A₀ B₀ ≡ .unit r : .sort s := fun H => by
  have ⟨_, hA⟩ := H.forallE_dom
  have ⟨_, hB⟩ := H.forallE_cod
  cases (H.probe hΓ).1 (.forallE_head hA hB) with | unit el => cases el

theorem sigma_nat_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sigma A₀ B₀ ≡ .nat : .sort s := fun H => by
  have ⟨_, hA⟩ := H.sigma_dom
  have ⟨_, hB⟩ := H.sigma_cod
  cases (H.probe hΓ).1 (.sigma_head hA hB) with | nat el => cases el

theorem sigma_unit_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sigma A₀ B₀ ≡ .unit r : .sort s := fun H => by
  have ⟨_, hA⟩ := H.sigma_dom
  have ⟨_, hB⟩ := H.sigma_cod
  cases (H.probe hΓ).1 (.sigma_head hA hB) with | unit el => cases el

theorem nat_unit_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .nat ≡ .unit r : .sort s := fun H => by
  cases (H.probe hΓ).1 (.nat (.refl trivial)) with | unit el => cases el

theorem nat_id_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .nat ≡ .id r A a b : .sort s := fun H => by
  cases (H.probe hΓ).1 (.nat (.refl trivial)) with | id el => cases el

theorem unit_id_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .unit r' ≡ .id r A a b : .sort s := fun H => by
  cases (H.probe hΓ).1 (.unit (.refl trivial)) with | id el => cases el

theorem forallE_sigma_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .forallE A₀ B₀ ≡ .sigma A₁ B₁ : .sort s := fun H => by
  have ⟨_, hA⟩ := H.forallE_dom
  have ⟨_, hB⟩ := H.forallE_cod
  cases (H.probe hΓ).1 (.forallE_head hA hB) with | sigma el => cases el

theorem forallE_id_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .forallE A₀ B₀ ≡ .id r A a b : .sort s := fun H => by
  have ⟨_, hA⟩ := H.forallE_dom
  have ⟨_, hB⟩ := H.forallE_cod
  cases (H.probe hΓ).1 (.forallE_head hA hB) with | id el => cases el

theorem sigma_id_inv (hΓ : ⊢ Γ) : ¬Γ ⊢ .sigma A₀ B₀ ≡ .id r A a b : .sort s := fun H => by
  have ⟨_, hA⟩ := H.sigma_dom
  have ⟨_, hB⟩ := H.sigma_cod
  cases (H.probe hΓ).1 (.sigma_head hA hB) with | id el => cases el

/-! ## Non-degeneracy on closed terms -/

/-- **`zero` and `succ zero` are not definitionally equal.** -/
theorem zero_ne_succ (hΓ : ⊢ Γ) : ¬Γ ⊢ .zero ≡ .succ .zero : .nat := fun H => by
  cases (H.probe hΓ).2 (.succ (.refl trivial)) with | zero el => cases el

theorem zero_ne_succ_zero : ¬[] ⊢ .zero ≡ .succ .zero : .nat := zero_ne_succ trivial
