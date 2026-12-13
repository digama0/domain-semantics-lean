import DomainSemantics.Sound.Basic

/-! # Soundness: proof irrelevance

`observations.tex`, Proposition 7.3(b): a semantic proof of a semantic proposition observes
nothing, so any two agree. -/

namespace DomainSemantics

open Token

theorem Sound.proofIrrel (sp : Sound Γ p p .prop) (sh : Sound Γ h h p) (sh' : Sound Γ h' h' p) :
    Sound Γ h h' p := by
  refine ⟨fun _ _ _ _ hA _ => ⟨fun hx => ?_, fun hx => ?_⟩, sh.ty⟩
  · exact sh.ty.eq_bot hA.left hx (sp.ty.noAccept hA.left) ▸ .bot
  · exact sh'.ty.eq_bot hA.right hx (sp.ty.noAccept hA.right) ▸ .bot
