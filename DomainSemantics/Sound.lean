import DomainSemantics.Sound.Sigma
import DomainSemantics.Sound.Prop
import DomainSemantics.Sound.Nat
import DomainSemantics.Sound.Y
import DomainSemantics.Sound.Id

/-! # Soundness

Every derivable judgement is semantically valid (`observations.tex`, Theorem 7.4): by induction
on the derivation, one lemma per rule. -/

namespace DomainSemantics

theorem Sound.left (h : Sound Γ t t' A) : Sound Γ t t A := ⟨h.eq.trans h.eq.symm, h.ty⟩

theorem IsDefEq.sound (hΓ : ⊢ Γ) (H : Γ ⊢ e ≡ e' : A) : Sound Γ e e' A := by
  induction H with
  | bvar hl => exact .bvar hl
  | symm h ih => exact .symm hΓ h (ih hΓ)
  | trans _ _ ih₁ ih₂ => exact (ih₁ hΓ).trans (ih₂ hΓ)
  | trans' _ _ ih₁ ih₂ => exact ⟨(ih₁ hΓ).eq.trans (ih₂ hΓ).eq, (ih₁ hΓ).ty⟩
  | sort => exact .sort
  | unit => exact .unit
  | star => exact .star
  | appDF hA hB hf ha _ _ ihB ihf iha =>
    exact .appDF hΓ hA hB hf ha (ihB ⟨hΓ, _, hA⟩) (ihf hΓ) (iha hΓ)
  | lamDF hA _ hb _ _ ihA _ ihb ihb' =>
    exact .lamDF hΓ hA hb (ihA hΓ) (ihb ⟨hΓ, _, hA.hasType.1⟩) (ihb' ⟨hΓ, _, hA.hasType.2⟩)
  | forallEDF hA hB hB' ihA ihB ihB' =>
    exact .forallEDF hA hB hB' (ihA hΓ) (ihB ⟨hΓ, _, hA.hasType.1⟩) (ihB' ⟨hΓ, _, hA.hasType.2⟩)
  | sigmaDF hA hB hB' ihA ihB ihB' =>
    exact .sigmaDF hA hB hB' (ihA hΓ) (ihB ⟨hΓ, _, hA.hasType.1⟩) (ihB' ⟨hΓ, _, hA.hasType.2⟩)
  | pairDF hA hB _ ha hb _ _ _ ihB _ iha ihb =>
    exact .pairDF hΓ hA.hasType.1 hB.hasType.1 ha.hasType.1 hb.hasType.1
      (ihB ⟨hΓ, _, hA.hasType.1⟩).left (iha hΓ) (ihb hΓ)
  | fstDF _ _ _ _ _ ihp => exact .fstDF (ihp hΓ)
  | sndDF hA hB _ _ _ ihB ihp => exact .sndDF hA hB (ihB ⟨hΓ, _, hA⟩) (ihp hΓ)
  | defeqDF hAB he ihAB ihe => exact .defeqDF hAB (ihAB hΓ) he (ihe hΓ)
  | beta hA _ he' _ _ _ ihe ihe' ihapp ihinst =>
    exact .beta hA he' (ihe ⟨hΓ, _, hA⟩) (ihe' hΓ) (ihapp hΓ) (ihinst hΓ)
  | eta _ _ ihe ihl => exact .eta (ihe hΓ) (ihl hΓ)
  | unit_eta _ ihe => exact .unit_eta (ihe hΓ) .star
  | pair_fst _ _ _ _ _ _ _ iha _ ihfst => exact .pair_fst (ihfst hΓ) (iha hΓ)
  | pair_snd _ _ _ _ _ _ _ _ ihb ihsnd => exact .pair_snd (ihsnd hΓ) (ihb hΓ)
  | fst_snd _ _ _ _ _ _ ihp ihpair => exact .fst_snd (ihp hΓ) (ihpair hΓ)
  | nat => exact .nat
  | zero => exact .zero
  | succDF hn ihn => exact .succDF hn.hasType.1 (ihn hΓ)
  | natCaseDF hC hM ha hb _ ihC ihM iha ihb =>
    have hΓN : ⊢ .nat::_ := ⟨hΓ, _, .nat⟩
    exact .natCaseDF hC.hasType.1 hM ha.hasType.1 hb.hasType.1 (ihC hΓN) (ihM hΓ) (iha hΓ)
      (ihb hΓN)
  | natCase_zero _ _ _ _ _ iha _ ihnc => exact .natCase_zero (ihnc hΓ) (iha hΓ)
  | natCase_succ _ hn _ _ _ _ _ ihn _ ihb ihnc ihinst =>
    exact .natCase_succ hn (ihn hΓ) (ihb ⟨hΓ, _, .nat⟩) (ihnc hΓ) (ihinst hΓ)
  | YDF hA hb hb' ihA ihb ihb' =>
    exact .YDF hΓ hA hb hb' (ihA hΓ) (ihb ⟨hΓ, _, hA.hasType.1⟩) (ihb' ⟨hΓ, _, hA.hasType.2⟩)
  | Y_unfold _ _ _ _ _ _ ihY ihinst => exact .Y_unfold (ihY hΓ) (ihinst hΓ)
  | idDF hA ha hb => exact .idDF hA ha hb
  | reflDF _ ha => exact .reflDF hΓ ha
  | trDF hA ha hb hC hC' hx hh hCb hid ihA _ ihb ihC ihC' ihx =>
    refine .trDF hΓ hA hb hCb (.trDF hA ha hb hC hC' hx hh hCb hid) (ihA hΓ) (ihb hΓ) ?_ ?_ (ihx hΓ)
    · exact ihC ⟨hΓ, _, hA.hasType.1⟩
    · exact ihC' ⟨hΓ, _, hA.hasType.2⟩
  | tr_refl hA ha hC hx htr _ _ _ ihx ihtr =>
    exact .tr_refl (.tr_refl hA ha hC hx htr) (ihtr hΓ) (ihx hΓ)
  | proofIrrel _ _ _ ihp ihh ihh' => exact .proofIrrel (ihp hΓ) (ihh hΓ) (ihh' hΓ)
