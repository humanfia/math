import Mathlib
import Submission.AnthropicFLT.Definitions.Def_M4aHerbrand_GenuineDescent
import Submission.AnthropicFLT.P2M.Util
import Submission.AnthropicFLT.P2M.Sol.S_M4aHerbrand_GenuineDescent_unitsMap_beta_mem_principalIdeles_iff

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
open NumberField M4aHerbrand M4aHerbrand.GenuineDescent

theorem M4aHerbrand.GenuineDescent.unitsMap_beta_mem_principalIdeles_iff
    (E F : Type*) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]
    (x : (AdeleRing (𝓞 E) E)ˣ) :
    Units.map (genuineBaseChange E F).β.toMonoidHom x ∈ principalIdeles (𝓞 F) F ↔
      x ∈ principalIdeles (𝓞 E) E := by p2m_exact_reverting @_root_.P2MW.S_M4aHerbrand_GenuineDescent_unitsMap_beta_mem_principalIdeles_iff.solution
