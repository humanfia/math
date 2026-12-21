import WangZahlLot.Obl.wz_frostman_derived_quadratic_trichotomy.CompositionQ
import WangZahlLot.Obl.wz_frostman_derived_quadratic_trichotomy.X318.StickyQ
import WangZahlLot.Obl.wz_frostman_derived_quadratic_trichotomy.X318.NonStickyQ

/-! The derived trichotomy from x0338's two quadratic-count branch proofs. -/

namespace WangZahlLot.Obl.wz_frostman_derived_quadratic_trichotomy

/-- **The derived trichotomy with the quadratic count.** -/
theorem trichotomyDerivedQ_holds : TrichotomyDerivedQ :=
  trichotomyDerivedQ_of_branches X318.stickyBranchStmtQ_holds X318.nonStickyBranchStmtQ_holds

end WangZahlLot.Obl.wz_frostman_derived_quadratic_trichotomy
