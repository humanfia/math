import Submission.Obl.hs304_odd_sphere_telescope_groups.SphereHopf
import Submission.Obl.hs304_odd_sphere_telescope_groups.CompositeArithmetic
import Submission.Obl.hs304_odd_sphere_telescope_groups.TelescopeVanishing

/-!
# Higher homotopy groups vanish in the odd-sphere factorial telescope

A free sphere map can be based at the standard point. The finite group at
that point has a common exponent. A sufficiently long bonding composite
has degree divisible by twice that exponent; Hopf classification and the
odd-sphere multiplication formula make the composite nullhomotopic.
-/

namespace Submission.Obl.hs304_odd_sphere_telescope_groups

open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

theorem telescope_higher_pi_subsingleton (j : ℕ)
    (hfin : ∀ m : ℕ, 2 * j + 3 < m → ∀ x : Sphere (2 * j + 3),
      Finite (HomotopyGroup.Pi m (Sphere (2 * j + 3)) x))
    (f : ℕ → C(Sphere (2 * j + 3), Sphere (2 * j + 3)))
    (e : HomologyCoordinate (Sphere (2 * j + 3)) (2 * j + 3))
    (hf : ∀ k z, e ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) (2 * j + 3)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (f k))) z) =
        ((k + 2 : ℕ) : ℤ) * e z)
    (t : Telescope f) (m : ℕ) (hnm : 2 * j + 3 < m) :
    Subsingleton (HomotopyGroup.Pi m (Telescope f) t) := by
  classical
  cases m with
  | zero => omega
  | succ r =>
    let b : Sphere (2 * j + 3) := basePt (2 * j + 1)
    let A := HomotopyGroup.Pi (r + 1) (Sphere (2 * j + 3)) b
    let : Finite A := hfin (r + 1) hnm b
    let N : ℕ := Nat.card A
    have hN : 0 < N := Nat.card_pos
    have hodd : Odd (2 * j + 1) := ⟨j, by omega⟩
    apply telescope_pi_subsingleton_of_eventually_null (r + 1) (by omega) f b
    intro k h
    obtain ⟨p, hp⟩ := exists_based_sphere_representative (by omega) h b
    have hporder : (loopClass p : A) ^ N = 1 := pow_card_eq_one'
    obtain ⟨a, hka, hdiv⟩ := exists_dvd_intervalMultiplier k (2 * N) (by omega)
    obtain ⟨q, hq⟩ := hdiv
    let g : C(Sphere (2 * j + 3), Sphere (2 * j + 3)) := forwardComposite f k a
    let F := (AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ)
      (2 * j + 3)).obj (ModuleCat.of ℤ ℤ)
    have hdeg : homologicalDegree e e g = (intervalMultiplier k a : ℤ) := by
      calc
        homologicalDegree e e g = (intervalMultiplier k a : ℤ) * e (e.symm 1) :=
          coordinate_forwardComposite F f e hf hka (e.symm 1)
        _ = (intervalMultiplier k a : ℤ) := by rw [LinearEquiv.apply_symm_apply, mul_one]
    obtain ⟨g', hg', hdeg'⟩ := exists_based_of_degree e (intervalMultiplier k a)
    have hgg' : g.Homotopic g' := sphere_maps_homotopic_of_degree_eq e g g'
      (hdeg.trans hdeg'.symm)
    have hdegpow : homologicalDegree e e g' = 2 * (N * q : ℕ) := by
      rw [hdeg', hq]
      push_cast
      ring
    have hk := class_basedLoop_eq_one hodd e r p N hporder q g' hg' hdegpow
    have hk' : (loopClass (basedLoop g' hg' p) :
        HomotopyGroup.Pi (r + 1) (Sphere (2 * j + 3)) b) = ⟦GenLoop.const⟧ :=
      hk.trans HomotopyGroup.one_def
    have hnull : GenLoop.Homotopic (basedLoop g' hg' p) GenLoop.const := Quotient.exact hk'
    have H := genLoopSphereMap_homotopic (by omega : 0 < r + 1) hnull
    rw [genLoopSphereMap_const] at H
    have hcomp : genLoopSphereMap (by omega : 0 < r + 1) (basedLoop g' hg' p) =
        g'.comp (genLoopSphereMap (by omega : 0 < r + 1) p) := by
      apply ContinuousMap.ext
      intro z
      obtain ⟨w, rfl⟩ := cubeSphereQuotient_surjective (by omega : 0 < r + 1) z
      exact (ContinuousMap.congr_fun (genLoopSphereMap_comp (by omega)
        (basedLoop g' hg' p)) w).trans
          (congrArg g' (ContinuousMap.congr_fun (genLoopSphereMap_comp (by omega) p) w).symm)
    rw [hcomp] at H
    exact ⟨a, hka, b, (hgg'.comp hp).trans H⟩

end Submission.Obl.hs304_odd_sphere_telescope_groups
