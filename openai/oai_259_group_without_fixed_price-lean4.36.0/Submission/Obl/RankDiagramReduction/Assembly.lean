import Submission.Obl.RankDiagramReduction.InnerSimple
import Submission.Obl.RankDiagramReduction.Monogons

set_option autoImplicit false

namespace Submission.Obl.RankDiagramReduction.Encoding

theorem compose (hcomponent : ComponentFactorization) (hdipole : DipoleShortening) : Reduction := by
  intro n c A G L _ _ x y W N d E r s h q p l g ρ α φ
    hinj hoverlap hcyclic hlift hmin hreal hpair hsphere hfaces
  have hc : connectedFin ρ α :=
    connected_of_component_factorization hcomponent x y c A W r s h q p l g ρ α φ
      hlift hmin hreal hpair hsphere hfaces
  refine ⟨hc, ?_, ?_, euler_of_connected q p ρ α φ hreal.1 hsphere hc⟩
  · exact inner_simple_of_dipole hdipole y c A W r s h q p l g ρ α φ
      hinj hoverlap hmin hreal hpair hsphere
      (face_lift x y A l g φ hreal.2.1 hlift hfaces) hc
  · exact Submission.Obl.RankDiagramReduction.no_monogons hreal.1 hreal.2.1
      hreal.2.2.2.2 hreal.2.2.2.1 hpair.1 hpair.2 hsphere.1 hfaces hcyclic

end Submission.Obl.RankDiagramReduction.Encoding
