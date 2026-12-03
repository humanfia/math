import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_sphere_telescope_lower_connectivity.TelescopeLowerGroups

-- imports: Submission.Lib.HS304LocalInterfaces
theorem Submission.hs304_sphere_telescope_lower_connectivity : ∀ (d : ℕ) (f : ℕ → C((Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)), (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2)))), ∀ (t : (Quot (fun p q : ℕ × (↥unitInterval × (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))) => ∃ (k : ℕ) (x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)))) (m : ℕ), 0 < m → m < d + 2 → Subsingleton (HomotopyGroup.Pi m (Quot (fun p q : ℕ × (↥unitInterval × (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))) => ∃ (k : ℕ) (x : (Submission.Lib.HS304LocalInterfaces.Sphere (d + 2))), p = (k, 1, x) ∧ q = (k + 1, 0, f k x))) t) := by
  intro d f t m _hm hmn
  exact Submission.Obl.hs304_sphere_telescope_lower_connectivity.telescope_lower_pi_subsingleton f hmn t
