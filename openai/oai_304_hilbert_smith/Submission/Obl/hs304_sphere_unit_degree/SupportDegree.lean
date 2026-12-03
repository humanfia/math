import Submission.Obl.hs304_sphere_unit_degree.Homotopy

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open Submission.Lib.HS304LocalInterfaces
open Submission.Lib.HS304SheafWitt
open Submission.Seed.HSPort.hs_newman
open Submission.Obl.hs304_odd_sphere_telescope_groups
open Submission.Obl.hs304_sphere_telescope_lower_connectivity
open scoped unitInterval

noncomputable section

/-- Additivity for maps glued on two disjoint open supports, with their common
value elsewhere retained explicitly. It contains no degree or orientation
comparison. -/
def BinarySupportAdditivity {X A : Type*} [TopologicalSpace X] [AddCommGroup A]
    (v : C(X, X) → A) : Prop :=
  ∀ (U V : Set X) (f g F : C(X, X)) (b : X),
    IsOpen U → IsOpen V → Disjoint U V →
    (∀ x, x ∉ U → f x = b) →
    (∀ x, x ∉ V → g x = b) →
    (∀ x, x ∈ U → F x = f x) →
    (∀ x, x ∈ V → F x = g x) →
    (∀ x, x ∉ U → x ∉ V → F x = b) →
    v F = v f + v g

section Values

variable {A : Type*} [AddCommGroup A] {l : ℕ}
    (v : C(Sphere (l + 2), Sphere (l + 2)) → A)
    (hhom : ∀ f g, f.Homotopic g → v f = v g)
    (hadd : BinarySupportAdditivity v)

-- The cube-half support geometry is the one used by the accepted
-- o030 SphereDegree.degree_transAt proof. Its named topology lemmas are
-- imported above; here they are applied to an arbitrary additive value.
include hhom hadd in
theorem value_transAt {y : Sphere (l + 2)} (i : Fin (l + 2))
    (p q : GenLoop (Fin (l + 2)) (Sphere (l + 2)) y) :
    v (genLoopSphereMap (by omega) (GenLoop.transAt i q p)) =
      v (genLoopSphereMap (by omega) q) + v (genLoopSphereMap (by omega) p) := by
  classical
  have hn : 0 < l + 2 := by omega
  let U : Set (Sphere (l + 2)) :=
    cubeSphereQuotient (l + 2) '' cubeHalf (l + 2) i true
  let V : Set (Sphere (l + 2)) :=
    cubeSphereQuotient (l + 2) '' cubeHalf (l + 2) i false
  let F := genLoopSphereMap hn (GenLoop.transAt i q p)
  let G₀ := genLoopSphereMap hn (GenLoop.transAt i q GenLoop.const)
  let G₁ := genLoopSphereMap hn (GenLoop.transAt i GenLoop.const p)
  have hF (t) : F (cubeSphereQuotient (l + 2) t) = GenLoop.transAt i q p t :=
    ContinuousMap.congr_fun (genLoopSphereMap_comp hn (GenLoop.transAt i q p)) t
  have hG₀ (t) : G₀ (cubeSphereQuotient (l + 2) t) =
      GenLoop.transAt i q GenLoop.const t :=
    ContinuousMap.congr_fun (genLoopSphereMap_comp hn (GenLoop.transAt i q GenLoop.const)) t
  have hG₁ (t) : G₁ (cubeSphereQuotient (l + 2) t) =
      GenLoop.transAt i GenLoop.const p t :=
    ContinuousMap.congr_fun (genLoopSphereMap_comp hn (GenLoop.transAt i GenLoop.const p)) t
  have hleft : ∀ z, z ∉ U → G₀ z = y := by
    intro z hz
    obtain ⟨t, rfl⟩ := cubeSphereQuotient_surjective hn z
    rw [hG₀]
    by_cases hb : t ∈ Cube.boundary (Fin (l + 2))
    · exact GenLoop.boundary _ t hb
    · have hint := interior_of_not_boundary hb
      rcases lt_trichotomy (t i : ℝ) (1 / 2) with hlt | heq | hgt
      · exact False.elim (hz ⟨t, ⟨hint, by simpa using hlt⟩, rfl⟩)
      · exact transAt_apply_half i q _ t heq
      · exact transAt_const_right i q t hgt
  have hright : ∀ z, z ∉ V → G₁ z = y := by
    intro z hz
    obtain ⟨t, rfl⟩ := cubeSphereQuotient_surjective hn z
    rw [hG₁]
    by_cases hb : t ∈ Cube.boundary (Fin (l + 2))
    · exact GenLoop.boundary _ t hb
    · have hint := interior_of_not_boundary hb
      rcases le_or_gt (t i : ℝ) (1 / 2) with hle | hgt
      · exact transAt_const_left i p t hle
      · exact False.elim (hz ⟨t, ⟨hint, by simpa using hgt⟩, rfl⟩)
  have hFU : ∀ z, z ∈ U → F z = G₀ z := by
    rintro z ⟨t, ht, rfl⟩
    have hti : (t i : ℝ) ≤ 1 / 2 := by simpa using ht.2.le
    rw [hF, hG₀]
    exact transAt_apply_of_le i q p GenLoop.const t hti
  have hFV : ∀ z, z ∈ V → F z = G₁ z := by
    rintro z ⟨t, ht, rfl⟩
    have hti : 1 / 2 < (t i : ℝ) := by simpa using ht.2
    rw [hF, hG₁]
    exact transAt_apply_of_lt i q GenLoop.const p t hti
  have hFoff : ∀ z, z ∉ U → z ∉ V → F z = y := by
    intro z hzU hzV
    obtain ⟨t, rfl⟩ := cubeSphereQuotient_surjective hn z
    rw [hF]
    by_cases hb : t ∈ Cube.boundary (Fin (l + 2))
    · exact GenLoop.boundary _ t hb
    · have hint := interior_of_not_boundary hb
      rcases lt_trichotomy (t i : ℝ) (1 / 2) with hlt | heq | hgt
      · exact False.elim (hzU ⟨t, ⟨hint, by simpa using hlt⟩, rfl⟩)
      · exact transAt_apply_half i q p t heq
      · exact False.elim (hzV ⟨t, ⟨hint, by simpa using hgt⟩, rfl⟩)
  have hv := hadd U V G₀ G₁ F y
    (isOpen_image_cubeHalf hn i true) (isOpen_image_cubeHalf hn i false)
    (disjoint_image_cubeHalf (l + 2) i) hleft hright hFU hFV hFoff
  have h₀ : v G₀ = v (genLoopSphereMap hn q) :=
    hhom _ _ (genLoopSphereMap_homotopic hn (homotopic_transAt_const_right i q))
  have h₁ : v G₁ = v (genLoopSphereMap hn p) :=
    hhom _ _ (genLoopSphereMap_homotopic hn (homotopic_transAt_const_left i p))
  exact hv.trans (congrArg₂ (· + ·) h₀ h₁)

def loopValue {y : Sphere (l + 2)}
    (a : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y) : A :=
  Quotient.lift (fun p => v (genLoopSphereMap (by omega) p))
    (fun _ _ h => hhom _ _ (genLoopSphereMap_homotopic _ h)) a

include hadd in
theorem loopValue_mul {y : Sphere (l + 2)}
    (a b : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y) :
    loopValue v hhom (a * b) = loopValue v hhom a + loopValue v hhom b := by
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q =>
      have hm : loopClass p * loopClass q = loopClass (GenLoop.transAt 0 q p) :=
        HomotopyGroup.mul_spec
      change loopValue v hhom (loopClass p * loopClass q) =
        loopValue v hhom (loopClass p) + loopValue v hhom (loopClass q)
      rw [hm]
      change v (genLoopSphereMap (by omega) (GenLoop.transAt 0 q p)) =
        v (genLoopSphereMap (by omega) p) + v (genLoopSphereMap (by omega) q)
      rw [value_transAt v hhom hadd, add_comm]

def loopValueHom (y : Sphere (l + 2)) :
    HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y →* Multiplicative A :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (loopValue v hhom a))
    (fun a b => congrArg Multiplicative.ofAdd (loopValue_mul v hhom hadd a b))

include hhom hadd

/-- A homotopy invariant value additive on disjoint supports is multiplication
of its value on the identity by the actual integral homological degree. -/
theorem value_eq_degree_zsmul
    (e : HomologyCoordinate (Sphere (l + 2)) (l + 2))
    (f : C(Sphere (l + 2), Sphere (l + 2))) :
    v f = homologicalDegree e e f • v (ContinuousMap.id _) := by
  classical
  let : PathConnectedSpace (Sphere (l + 2)) := spherePathConnectedSpace _ (by omega)
  let y := cubeSpherePoint (l + 2)
  let γ : HomotopyGroup.Pi (l + 2) (Sphere (l + 2)) y :=
    loopClass (sphereQuotientLoop (l + 2))
  have hγ : loopDegree e γ = 1 := by
    change homologicalDegree e e (genLoopSphereMap (by omega)
      (sphereQuotientLoop (l + 2))) = 1
    rw [genLoopSphereMap_sphereQuotientLoop, homologicalDegree_id]
  obtain ⟨p, hp⟩ := exists_based_sphere_representative (by omega) f y
  let a := loopClass p
  let z := loopDegree e a
  have hpow : loopDegree e (γ ^ z) = z := by
    have h := congrArg Multiplicative.toAdd ((loopDegreeHom e y).map_zpow γ z)
    change loopDegree e (γ ^ z) = z • loopDegree e γ at h
    simpa only [hγ, zsmul_eq_mul, mul_one, Int.cast_id] using h
  have ha : a = γ ^ z := loopDegree_injective e y hpow.symm
  have hvalγ : loopValueHom v hhom hadd y γ =
      Multiplicative.ofAdd (v (ContinuousMap.id _)) := by
    change Multiplicative.ofAdd (v (genLoopSphereMap (by omega)
      (sphereQuotientLoop (l + 2)))) = _
    rw [genLoopSphereMap_sphereQuotientLoop]
  have hval : loopValue v hhom a = z • v (ContinuousMap.id _) := by
    have h := congrArg Multiplicative.toAdd
      ((loopValueHom v hhom hadd y).map_zpow γ z)
    rw [hvalγ] at h
    change loopValue v hhom (γ ^ z) = z • v (ContinuousMap.id _) at h
    simpa only [ha] using h
  have hz : z = homologicalDegree e e f :=
    (homologicalDegree_homotopic e e hp).symm
  calc
    v f = v (genLoopSphereMap (by omega) p) := hhom _ _ hp
    _ = loopValue v hhom a := rfl
    _ = z • v (ContinuousMap.id _) := hval
    _ = homologicalDegree e e f • v (ContinuousMap.id _) := by rw [hz]

end Values

/-- The only remaining input to the integral unit-degree law can be binary
additivity of the actual geometric pushforward. -/
theorem sphere_unit_degree_of_binary_support_additivity {j : ℕ} (T : Geometry j)
    (hadd : BinarySupportAdditivity (fun f : C(Sphere (2 * j + 3), Sphere (2 * j + 3)) =>
      spherePush T f (sphereUnit T)))
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) = sphereDegree (2 * j + 2) f • sphereUnit T := by
  let v : C(Sphere (2 * j + 3), Sphere (2 * j + 3)) → sphereGroup T :=
    fun g => spherePush T g (sphereUnit T)
  have hhom : ∀ f g, f.Homotopic g → v f = v g := by
    intro f g h
    exact congrArg (fun P => P (sphereUnit T))
      (T.pushHomotopy (TestSpace.sphere (2 * j + 3))
        (TestSpace.sphere (2 * j + 3)) f g h)
  have hvid : v (ContinuousMap.id _) = sphereUnit T := by
    change T.wittPush _ _ (ContinuousMap.id _) (sphereUnit T) = sphereUnit T
    rw [T.pushIdentity]
    rfl
  have hv := value_eq_degree_zsmul (l := 2 * j + 1) v hhom hadd
    (sphereHomologyCoordinate (2 * j + 2)) f
  change v f = homologicalDegree (sphereHomologyCoordinate (2 * j + 2))
    (sphereHomologyCoordinate (2 * j + 2)) f • sphereUnit T
  simpa only [hvid] using hv

end

end Submission.Obl.hs304_sphere_unit_degree
