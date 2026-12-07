import Submission.Obl.RankBigonMatching.Interfaces
import Submission.Obl.RankBigonMatching.Local

namespace Submission.Obl.RankBigonMatching

 theorem corner_model : CornerModel := by
  intro N d q p ρ α φ hp hα hφ hs hl
  have H : PortSystem q p ρ :=
    ⟨fun v => ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩, fun v => (hp v).2.2.2⟩
  refine ⟨H.source_rotate, ?_, ?_⟩
  · intro i
    exact (H.cycle (q i)).minimalPeriod_eq_length ((H.mem_iff _ _).mpr rfl)
  · intro v
    constructor
    · intro i hi hb
      obtain ⟨ha, hf⟩ := H.bigon_outer hα hφ hs (fun v => by have := hl v; omega) hi hb
      exact ⟨ha, by simpa only [hφ, Equiv.Perm.mul_apply] using hf⟩
    · exact H.fiber_weight hα hφ v

end Submission.Obl.RankBigonMatching
