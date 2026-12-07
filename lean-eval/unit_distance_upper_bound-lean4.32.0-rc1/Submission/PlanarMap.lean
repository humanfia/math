import ChallengeDeps

namespace Submission.PlanarMap

open scoped Classical Finset

/-- The finite data from a genus-zero embedding needed for a linear edge
estimate. `incident f` records the distinct edges on the boundary of a face. -/
structure Certificate
    (V : Type*) [Fintype V] (E : Finset (Sym2 V)) where
  Face : Type
  faceFintype : Fintype Face
  faceDecidableEq : DecidableEq Face
  incident : Face → Finset ↥E
  euler_le : #E ≤ Fintype.card V + Fintype.card Face
  three_le_incident : ∀ f, 3 ≤ #(incident f)
  incident_le_two : ∀ e : ↥E, #{f : Face | e ∈ incident f} ≤ 2

namespace Certificate

variable {V : Type*} [Fintype V] {E : Finset (Sym2 V)}

attribute [local instance] Certificate.faceFintype
attribute [local instance] Certificate.faceDecidableEq

/-- Swap the face and edge coordinates of a face-edge incidence. -/
def incidenceEquiv (C : Certificate V E) :
    (Σ f : C.Face, ↥(C.incident f)) ≃
      (Σ e : ↥E, {f : C.Face // e ∈ C.incident f}) where
  toFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Double-counting face-edge incidences. -/
lemma three_mul_card_faces_le_two_mul_card_edges
    (C : Certificate V E) :
    3 * Fintype.card C.Face ≤ 2 * #E := by
  classical
  calc
    3 * Fintype.card C.Face =
        ∑ _f : C.Face, 3 := by
          simpa using (Nat.mul_comm 3 (Fintype.card C.Face))
    _ ≤ ∑ f : C.Face, #(C.incident f) := by
      exact Finset.sum_le_sum fun f _ => C.three_le_incident f
    _ = Fintype.card (Σ f : C.Face, ↥(C.incident f)) := by
      rw [Fintype.card_sigma]
      simp
    _ = Fintype.card
        (Σ e : ↥E, {f : C.Face // e ∈ C.incident f}) :=
      Fintype.card_congr C.incidenceEquiv
    _ = ∑ e : ↥E, #{f : C.Face | e ∈ C.incident f} := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro e _he
      exact Fintype.card_subtype fun f : C.Face =>
        e ∈ C.incident f
    _ ≤ ∑ _e : ↥E, 2 := by
      exact Finset.sum_le_sum fun e _ => C.incident_le_two e
    _ = 2 * #E := by
      simpa using (Nat.mul_comm (#E) 2)

/-- Euler's inequality and the two face-incidence properties give a
deliberately coarse `3 |V|` edge bound. -/
lemma card_edges_le_three_mul_card_vertices
    (C : Certificate V E) :
    #E ≤ 3 * Fintype.card V := by
  have hcombined :
      3 * #E ≤ 3 * Fintype.card V + 2 * #E := by
    calc
      3 * #E ≤ 3 * (Fintype.card V + Fintype.card C.Face) :=
        Nat.mul_le_mul_left 3 C.euler_le
      _ = 3 * Fintype.card V + 3 * Fintype.card C.Face := by
        omega
      _ ≤ 3 * Fintype.card V + 2 * #E :=
        Nat.add_le_add_left
          C.three_mul_card_faces_le_two_mul_card_edges _
  omega

end Certificate

/-- A certificate whose faces are fibers of a map from oriented darts. -/
structure DartCertificate
    (V : Type*) [Fintype V] (E : Finset (Sym2 V)) where
  Face : Type
  faceFintype : Fintype Face
  Dart : Type
  dartFintype : Fintype Dart
  faceOf : Dart → Face
  card_darts : Fintype.card Dart = 2 * #E
  euler_le : #E ≤ Fintype.card V + Fintype.card Face
  three_le_faceFiber : ∀ f : Face, 3 ≤ Fintype.card {d : Dart // faceOf d = f}

namespace DartCertificate

variable {V : Type*} [Fintype V] {E : Finset (Sym2 V)}

attribute [local instance] DartCertificate.faceFintype
attribute [local instance] DartCertificate.dartFintype

/-- The fibers of `faceOf` partition the dart type. -/
lemma three_mul_card_faces_le_two_mul_card_edges
    (C : DartCertificate V E) :
    3 * Fintype.card C.Face ≤ 2 * #E := by
  classical
  calc
    3 * Fintype.card C.Face =
        ∑ _f : C.Face, 3 := by
          simpa using (Nat.mul_comm 3 (Fintype.card C.Face))
    _ ≤ ∑ f : C.Face, Fintype.card {d : C.Dart // C.faceOf d = f} := by
      exact Finset.sum_le_sum fun f _ => C.three_le_faceFiber f
    _ = Fintype.card C.Dart := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv C.faceOf)
    _ = 2 * #E := C.card_darts

/-- The dart-orbit form of the coarse planar edge bound. -/
lemma card_edges_le_three_mul_card_vertices
    (C : DartCertificate V E) :
    #E ≤ 3 * Fintype.card V := by
  have hcombined :
      3 * #E ≤ 3 * Fintype.card V + 2 * #E := by
    calc
      3 * #E ≤ 3 * (Fintype.card V + Fintype.card C.Face) :=
        Nat.mul_le_mul_left 3 C.euler_le
      _ = 3 * Fintype.card V + 3 * Fintype.card C.Face := by
        omega
      _ ≤ 3 * Fintype.card V + 2 * #E :=
        Nat.add_le_add_left
          C.three_mul_card_faces_le_two_mul_card_edges _
  omega

end DartCertificate

end Submission.PlanarMap
