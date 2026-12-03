import Submission.Obl.RankBigonMatching.Interfaces
import Submission.Obl.RankBigonMatching.Model
import Submission.Obl.RankBigonMatching.Matching

namespace Submission.Obl.RankBigonMatching

theorem portSystem_of_ports {N d : ℕ} {q : Fin d → Option (Fin N)}
    {p : Option (Fin N) → List (Fin d)} {ρ : Equiv.Perm (Fin d)}
    (hp : ports q p ρ) : PortSystem q p ρ where
  cycle v := ⟨(hp v).1, (hp v).2.1, (hp v).2.2.1⟩
  mem_iff := fun v => (hp v).2.2.2

theorem match_reading : MatchReading := by
  intro n N d G instG q p l h ρ α φ hp hs hperiod hpair hφ hfaces hmono v b hb
  have hP := portSystem_of_ports hp
  constructor
  · intro hall
    exact fullMatch_of_all_bigons hP.cycle hP.mem_iff hpair.1 hpair.2 hφ hfaces hmono
      hb (hall b hb).1 (fun i hi => (hall i hi).2)
  · intro k hk hki hkl houter hbigon
    refine ⟨?_, ?_⟩
    · exact longMatch_of_bigon_run hP.cycle hP.mem_iff hpair.1 hpair.2 hφ hfaces hmono
        hb (by simpa using houter 0 hk) hk hki hkl hbigon
    · intro j hj
      rw [bigon_run_pairing hpair.1 hφ b k hbigon j hj, hpair.1]

end Submission.Obl.RankBigonMatching
