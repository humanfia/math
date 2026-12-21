import WangZahlLot.Obl.wz_broad_grains_improvement.Frostman.Stmts
import WangZahlLot.Obl.wz_broad_grains_improvement.Frostman.G027.Glue

/- Adapted from the internal o015/x0589 assembly at effb3d2,
   WangZahlLot/Obl/wz_frostman_all_scales_volume/G027/Main.lean; original session credits below are retained. -/

/-!
The glue of o027's split (session x0081): sticky twisted extraction from accepted o060, o061,
o063 and the C2 regularization of grains (taken as a hypothesis).
-/

theorem WangZahlLot.Obl.wz_broad_grains_improvement.Frostman.G027.main_of (h062 : WangZahlLot.Obl.wz_broad_grains_improvement.Frostman.Stmts.O062) :
    WangZahlLot.Obl.wz_broad_grains_improvement.Frostman.Stmts.O027 := by
  exact WangZahlLot.Obl.wz_broad_grains_improvement.Frostman.G027.extraction_of_children h062
