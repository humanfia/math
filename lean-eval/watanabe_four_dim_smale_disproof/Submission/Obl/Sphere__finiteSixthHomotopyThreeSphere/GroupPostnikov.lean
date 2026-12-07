import Submission.Lib.KanPostnikovSection
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.GroupSimplex
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.Transgression
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Homotopy
import Submission.Obl.Configuration__existsPoweredPairDirection.SpherePower

/-! # A homological criterion on the fifth Postnikov section of the quaternionic sphere -/

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

open CategoryTheory Opposite SSet Submission.Lib.KanPostnikovSection
open scoped Simplicial Quaternion
open Submission.Obl.Configuration__existsPoweredPairDirection

theorem skeletonProj_eq_iff_faces (S : SSet.{0}) (k : ℕ) (s t : S _⦋k+1⦌) :
    (skeletonProj S k).app _ s = (skeletonProj S k).app _ t ↔ ∀ i, S.δ i s = S.δ i t := by
  rw [skeletonProj_eq_iff]
  constructor
  · exact fun h i ↦ h k le_rfl (SimplexCategory.δ i).op
  · intro h m hm θ
    have hn : ¬ Function.Surjective θ.unop.toOrderHom := by
      intro hs
      have := Fintype.card_le_of_surjective _ hs
      simp only [Fintype.card_fin] at this
      change k + 1 + 1 ≤ m + 1 at this
      omega
    obtain ⟨i,ψ,hψ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ.unop hn
    have eq : θ = (SimplexCategory.δ i).op ≫ ψ.op := Quiver.Hom.unop_inj hψ
    rw [eq, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (S.map ψ.op) (h i)

/-- In a topological group the homotopy one degree above a Postnikov cutoff
is finite when its ordinary homology and the next homology of the cutoff are finite. -/
theorem finite_pi_of_finite_skeletonQuot (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ)
    [Finite (((sing (X := G)).chainComplex (ModuleCat.of ℤ ℤ)).homology (n+2))]
    [Finite (((skeletonQuot (sing (X := G)) (n+1)).chainComplex (ModuleCat.of ℤ ℤ)).homology (n+3))] :
    Finite (HomotopyGroup.Pi (n+2) G 1) := by
  let p := skeletonProj (sing (X := G)) (n+1)
  have surj m := skeletonProj_surjective (sing (X := G)) (n+1) (op ⦋m⦌)
  obtain ⟨u, hδ, hr⟩ := exists_group_difference_cochain n p (surj _) (skeletonProj_eq_iff_faces _ _)
  apply finite_of_face_differences (A := Additive (HomotopyGroup.Pi (n+2) G 1)) p (n+1) surj u hδ hr
  intro f
  exact Finite.of_surjective f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict)

private noncomputable abbrev Q := UnitQuaternion
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The face pairing for a null-homologous simplex in a topological group kills a positive
power of its cubical class, fixing the whole boundary. -/
theorem isMulTorsion_pi_of_homology_zero (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PathConnectedSpace G] (n : ℕ)
    (hG : Subsingleton (integralHomology G (n+1))) : IsMulTorsion (HomotopyGroup.Pi (n+1) G 1) := by
  apply isMulTorsion_pi_of_simplex_power
  intro f hf
  obtain ⟨F⟩ := exists_facePairs G f 1 hf hG
  obtain ⟨d,hd,H⟩ := homotopic_power_of_facePairs F hf
  exact ⟨d,hd,by simpa [border] using H⟩

private theorem pathConnected_quaternions : PathConnectedSpace Q :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere (by
    rw [← Module.finrank_eq_rank]
    norm_cast
    rw [Quaternion.finrank_eq_four]
    decide) _ zero_le_one)

private noncomputable def piSphereEquiv (n : ℕ) (b : S³) [NeZero n] :
    HomotopyGroup.Pi n Q 1 ≃* HomotopyGroup.Pi n S³ b :=
  let e := (Homeomorph.mulLeft (quatSphereHomeo.symm b)).trans quatSphereHomeo
  Submission.Obl.Frames__sixthHomotopyViaSpinCover.piHomeomorph (N := Fin n) e (x := 1) (y := b)
    (by simp [e])

/-- All the higher homotopy groups of the unit three-sphere are torsion. -/
theorem sphere_higher_pi_torsion (n : ℕ) [NeZero n] (hn : 3 < n) (b : S³) :
    IsMulTorsion (HomotopyGroup.Pi n S³ b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have := pathConnected_quaternions
  have h := isMulTorsion_pi_of_homology_zero Q n (quaternion_homology_zero _ hn)
  let e := piSphereEquiv (n+1) b
  intro a
  rw [← e.apply_symm_apply a]
  exact e.toMonoidHom.isOfFinOrder (h (e.symm a))

/-- Finitely generated integral H₇ of the fifth Postnikov quotient suffices.
The homotopy-valued transgression then has finitely generated torsion image. -/
theorem finiteSixth_of_fifthTruncation_fg
    (h₇ : Module.Finite ℤ (((skeletonQuot (sing (X := Q)) 5).chainComplex (ModuleCat.of ℤ ℤ)).homology 7)) :
    ∀ b : S³, Finite (HomotopyGroup.Pi 6 S³ b) := by
  let p := skeletonProj (sing (X := Q)) 5
  have surj m := skeletonProj_surjective (sing (X := Q)) 5 (op ⦋m⦌)
  obtain ⟨u, hδ, hr⟩ := exists_group_difference_cochain 4 p (surj _) (skeletonProj_eq_iff_faces _ _)
  have : Subsingleton (((sing (X := Q)).chainComplex (ModuleCat.of ℤ ℤ)).homology 6) := quaternion_homology_zero 6 (by decide)
  have := pathConnected_quaternions
  have ht := isMulTorsion_pi_of_homology_zero Q 5 (quaternion_homology_zero 6 (by decide))
  have : Finite (Additive (HomotopyGroup.Pi 6 Q 1)) := by
    apply finite_of_face_differences p 5 surj u hδ hr
    intro f
    have : Module.Finite ℤ f.range := Module.Finite.of_surjective f.rangeRestrict
      (LinearMap.range_eq_top.mp f.range_rangeRestrict)
    apply Module.finite_of_fg_torsion
    apply isAddTorsion_iff_isTorsion_int.mp
    intro a
    obtain ⟨d,hd,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht a.val.toMul)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d,hd,Subtype.ext (congrArg Additive.ofMul he)⟩
  have : Finite (HomotopyGroup.Pi 6 Q 1) := ‹Finite (Additive (HomotopyGroup.Pi 6 Q 1))›
  intro b
  exact Finite.of_equiv _ (piSphereEquiv 6 b).toEquiv

/-- Finite H₇ of the fifth Postnikov quotient is a sufficient special case. -/
theorem finiteSixth_of_fifthTruncation
    (h₇ : Finite (((skeletonQuot (sing (X := Q)) 5).chainComplex (ModuleCat.of ℤ ℤ)).homology 7)) :
    ∀ b : S³, Finite (HomotopyGroup.Pi 6 S³ b) :=
  finiteSixth_of_fifthTruncation_fg inferInstance

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
