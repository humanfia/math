import Mathlib

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

variable {R : Type*} [CommRing R] [Algebra ℝ R] {ι : Type*}

/-- Functions with bounded derivatives up to the indicated order form an algebra. -/
def boundedJetAlg (d : ι → Derivation ℝ R R) (B : Subalgebra ℝ R) : ℕ → Subalgebra ℝ R
  | 0 => B
  | k+1 =>
    { carrier := {f | f ∈ boundedJetAlg d B k ∧ ∀ i, d i f ∈ boundedJetAlg d B k}
      mul_mem' := by
        rintro f g ⟨hf,hdf⟩ ⟨hg,hdg⟩
        refine ⟨mul_mem hf hg,fun i => ?_⟩
        rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        exact add_mem (mul_mem hf (hdg i)) (mul_mem hg (hdf i))
      add_mem' := by
        rintro f g ⟨hf,hdf⟩ ⟨hg,hdg⟩
        exact ⟨add_mem hf hg,fun i => by rw [map_add]; exact add_mem (hdf i) (hdg i)⟩
      algebraMap_mem' := by
        intro r
        exact ⟨(boundedJetAlg d B k).algebraMap_mem r,fun i => by
          rw [Derivation.map_algebraMap]; exact (boundedJetAlg d B k).zero_mem⟩ }

/-- The corresponding additive space of decaying derivatives. -/
def decayingJetModule (d : ι → Derivation ℝ R R) (Z : Submodule ℝ R) : ℕ → Submodule ℝ R
  | 0 => Z
  | k+1 =>
    { carrier := {f | f ∈ decayingJetModule d Z k ∧ ∀ i, d i f ∈ decayingJetModule d Z k}
      zero_mem' := ⟨(decayingJetModule d Z k).zero_mem,fun i => by
        rw [map_zero]; exact (decayingJetModule d Z k).zero_mem⟩
      add_mem' := by
        rintro f g ⟨hf,hdf⟩ ⟨hg,hdg⟩
        exact ⟨add_mem hf hg,fun i => by rw [map_add]; exact add_mem (hdf i) (hdg i)⟩
      smul_mem' := by
        rintro r f ⟨hf,hdf⟩
        refine ⟨(decayingJetModule d Z k).smul_mem r hf,fun i => ?_⟩
        rw [Derivation.map_smul]
        exact (decayingJetModule d Z k).smul_mem r (hdf i) }

lemma boundedJetAlg_succ (d : ι → Derivation ℝ R R) (B : Subalgebra ℝ R) (k : ℕ) (f : R) :
    f ∈ boundedJetAlg d B (k+1) ↔ f ∈ boundedJetAlg d B k ∧ ∀ i, d i f ∈ boundedJetAlg d B k :=
  Iff.rfl

lemma decayingJetModule_succ (d : ι → Derivation ℝ R R) (Z : Submodule ℝ R) (k : ℕ) (f : R) :
    f ∈ decayingJetModule d Z (k+1) ↔ f ∈ decayingJetModule d Z k ∧
      ∀ i, d i f ∈ decayingJetModule d Z k := Iff.rfl

/-- Multiplication by bounded jets preserves decaying jets. -/
theorem decayingJet_mul (d : ι → Derivation ℝ R R) (B : Subalgebra ℝ R) (Z : Submodule ℝ R)
    (hBZ : ∀ f ∈ B, ∀ g ∈ Z, f*g ∈ Z) (k : ℕ) {f g : R}
    (hf : f ∈ boundedJetAlg d B k) (hg : g ∈ decayingJetModule d Z k) :
    f*g ∈ decayingJetModule d Z k := by
  induction k generalizing f g with
  | zero => exact hBZ f hf g hg
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun i => ?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm g (d i f)]
    exact add_mem (ih hf.1 (hg.2 i)) (ih (hf.2 i) hg.1)

/-- Time integration commutes with every spatial derivative when the two
derivations commute. This lifts an integrable-rate bound to all jet orders. -/
theorem boundedJet_of_decaying_time (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (B : Subalgebra ℝ R) (Z : Submodule ℝ R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (hTI : ∀ f, dt f ∈ Z → f ∈ B) (k : ℕ) (f : R)
    (hf : dt f ∈ decayingJetModule d Z k) : f ∈ boundedJetAlg d B k := by
  induction k generalizing f with
  | zero => exact hTI f hf
  | succ k ih =>
    exact ⟨ih f hf.1,fun i => ih (d i f) (by rw [hdt]; exact hf.2 i)⟩

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
