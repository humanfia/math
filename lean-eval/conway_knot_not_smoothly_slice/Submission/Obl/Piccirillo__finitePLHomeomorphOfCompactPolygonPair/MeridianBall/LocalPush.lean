-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/LocalPush.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Inward
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Marking
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineCutoff

open Set Function Filter Metric Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

theorem inverse_affine_germ (h : R3 ≃ₜ R3) {x : R3} (hx : HasAffineFormulasAt h x) :
    HasAffineFormulasAt h.symm (h x) := by
  obtain ⟨F,hF⟩ := hx
  obtain ⟨r,hr,hrF⟩ := nhds_basis_closedBall.mem_iff.mp hF
  let C := closedBall x r
  let q := h.image C
  have hreg : closure (interior C) = C := by
    rw [show C = closedBall x r from rfl,interior_closedBall x hr.ne',closure_ball x hr.ne']
  obtain ⟨G,hG⟩ := inverse_formulas_of_regular_source q (isCompact_closedBall x r) hreg F
    (fun y => hrF y.2)
  refine ⟨G,?_⟩
  have hC : C ∈ 𝓝 (h.symm (h x)) := by rw [h.symm_apply_apply]; exact closedBall_mem_nhds x hr
  filter_upwards [h.symm.continuous.continuousAt.tendsto.eventually_mem hC] with z hz
  have hm : z ∈ h '' C := ⟨h.symm z,hz,h.apply_symm_apply z⟩
  exact hG ⟨z,hm⟩

/-- Conjugation by a homeomorphism with PL germs on the compact support of a
finite-affine displacement gives a global finite-affine map. -/
theorem formulas_conjugate_on_support (h g : R3 ≃ₜ R3) {K : Set R3} (hc : IsCompact K)
    (hPL : ∀ x ∈ K, HasAffineFormulasAt h x) (gF : Formulas g) (hfix : EqOn g id Kᶜ) :
    Formulas (h.symm.trans (g.trans h)) := by
  classical
  obtain ⟨H,hH⟩ := compact_formulas hc h hPL
  obtain ⟨N,hN⟩ := compact_formulas (hc.image h.continuous) h.symm (by
    rintro _ ⟨x,hx,rfl⟩
    exact inverse_affine_germ h (hPL x hx))
  obtain ⟨G,hG⟩ := gF
  refine ⟨insert (AffineMap.id ℝ R3) (Finset.image₂ AffineMap.comp H (Finset.image₂ AffineMap.comp G N)),fun z => ?_⟩
  by_cases hz : h.symm z ∈ K
  · have hg : g (h.symm z) ∈ K := by
      by_contra hn
      have he : g (h.symm z) = h.symm z := g.injective (hfix hn)
      exact hn (he.symm ▸ hz)
    obtain ⟨a,ha,ea⟩ := hH _ hg
    obtain ⟨b,hb,eb⟩ := hG (h.symm z)
    obtain ⟨c,hc,ec⟩ := hN z ⟨h.symm z,hz,h.apply_symm_apply z⟩
    exact ⟨a.comp (b.comp c),Finset.mem_insert_of_mem (Finset.mem_image₂.mpr
      ⟨a,ha,_,Finset.mem_image₂.mpr ⟨b,hb,c,hc,rfl⟩,rfl⟩),
      ea.trans (congrArg a (eb.trans (congrArg b ec)))⟩
  · refine ⟨_,Finset.mem_insert_self ..,?_⟩
    change h (g (h.symm z)) = z
    rw [hfix hz,id_eq,h.apply_symm_apply]

/-- A finite-affine embedded disk in the closed image tetrahedron can have unintended
contacts with its wall. If the ambient marking is PL at those contacts, a displacement
retains the marked rim and puts the whole open disk strictly inside. -/
theorem proper_of_weak_disk (b : AffineBasis (Fin 4) ℝ R3) (h : R3 ≃ₜ R3)
    {P : Set R3} (d : sectionDisk b ≃ₜ P) (hD : HasAffineFormulas d (sectionDisk b))
    (hP : P ⊆ h '' solid b)
    (hrim : ∀ x : sectionDisk b, x.val ∈ frontier (solid b) → (d x).val = h x.val)
    (hPL : ∀ x ∈ h ⁻¹' P ∩ frontier (solid b), HasAffineFormulasAt h x) :
    ∃ (Q : Set R3) (f : sectionDisk b ≃ₜ Q), HasAffineFormulas f (sectionDisk b) ∧
      (∀ x : sectionDisk b, x.val ∈ frontier (solid b) → (f x).val = h x.val) ∧
      ∀ x : sectionDisk b, x.val ∉ frontier (solid b) → (f x).val ∈ h '' interior (solid b) := by
  let A := h ⁻¹' P ∩ frontier (solid b)
  have hdc : IsCompact (sectionDisk b) :=
    (((finite_singleton (b 3)).insert (b 2)).insert (midpoint ℝ (b 0) (b 1))).isCompact_convexHull ℝ
  let : CompactSpace (sectionDisk b) := isCompact_iff_compactSpace.mp hdc
  have hPc : IsCompact P := isCompact_iff_compactSpace.mpr d.compactSpace
  have hcB : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  have hAc : IsCompact A :=
    (hcB.of_isClosed_subset isClosed_frontier hcB.isClosed.frontier_subset).inter_left
      (hPc.isClosed.preimage h.continuous)
  obtain ⟨β,k,K,hβ,Fβ,hK,hKU,β₀,β₁,βoff⟩ := exists_affine_cutoff hAc (isOpen_affine_locus h) hPL
  let a := b.coord 0 - b.coord 1
  obtain ⟨n,ha⟩ := Slicing.affine_lipschitz a
  let γ (x : R3) := min (β x) |a x|
  have γF : Formulas γ := Fβ.min (Formulas.affine a).abs
  have abL : LipschitzWith n (fun x : R3 => |a x|) := by
    simpa only [Function.comp_def,Real.norm_eq_abs,one_mul] using (lipschitzWith_one_norm (E := ℝ)).comp ha
  have γL : LipschitzWith (max k n) γ := hβ.min abL
  have γ₀ (x) : 0 ≤ γ x := le_min (β₀ x) (abs_nonneg _)
  obtain ⟨g,gF,gfix,gin⟩ := inward_by_cutoff b γ γL γF γ₀
  have off : EqOn g id Kᶜ := fun x hx => gfix x (by simp [γ,βoff hx])
  let v := h.symm.trans (g.trans h)
  have vF := formulas_conjugate_on_support h g hK hKU gF off
  let f := d.trans (v.image P)
  have fe (x : sectionDisk b) : (f x).val = v (d x).val := rfl
  have dF : ChartFormulas d := by obtain ⟨F,hF⟩ := hD; exact ⟨F,fun x => hF x x.2⟩
  obtain ⟨F,hF⟩ := dF.trans (ChartFormulas.of_ambient vF (d := v.image P) (fun _ => rfl))
  refine ⟨_,f,⟨F,fun x _ => hF x⟩,?_,?_⟩
  · intro x hx
    rw [fe,hrim x hx]
    change h (g (h.symm (h x.val))) = h x.val
    rw [h.symm_apply_apply,gfix]
    have he := (sectionDisk_eq_weights b (sectionDisk_subset_solid b x.2)).mp x.2
    simp [γ,a,he,β₀]
  · intro x hx
    let y := h.symm (d x).val
    have ey : h y = (d x).val := h.apply_symm_apply _
    have hB : y ∈ solid b := by
      obtain ⟨z,hz,ez⟩ := hP (d x).2
      exact h.injective (ey.trans ez.symm) ▸ hz
    refine ⟨g y,?_,rfl⟩
    by_cases hp : 0 < γ y
    · exact gin y hB hp
    rw [gfix _ (le_antisymm (not_lt.mp hp) (γ₀ y))]
    by_contra hn
    have hfr : y ∈ frontier (solid b) := ⟨subset_closure hB,hn⟩
    have hin : y ∈ A := ⟨show h y ∈ P from ey.symm ▸ (d x).2,hfr⟩
    have he : b.coord 0 y ≠ b.coord 1 y := by
      intro e
      have hy := (sectionDisk_eq_weights b hB).mpr e
      have dy := (hrim ⟨y,hy⟩ hfr).trans ey
      exact hx ((congrArg Subtype.val (d.injective (Subtype.ext dy))) ▸ hfr)
    exact hp (lt_min (lt_of_lt_of_le zero_lt_one (β₁ y hin)) (abs_pos.mpr (sub_ne_zero.mpr he)))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
