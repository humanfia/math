import Submission.Obl.RankBigonMatching.Bigons
import Submission.Obl.RankFaceCurvature

namespace Submission.Obl.RankBigonMatching

/-- The port lists are the fibers of the vertex map and enumerate its cycles. -/
structure PortSystem {D V : Type*} (q : D → V) (p : V → List D)
    (ρ : Equiv.Perm D) : Prop where
  cycle : ∀ v, PortCycle ρ (p v)
  mem_iff : ∀ v i, i ∈ p v ↔ q i = v

namespace PortSystem

variable {D V : Type*} {q : D → V} {p : V → List D} {ρ : Equiv.Perm D}

 theorem source_rotate (h : PortSystem q p ρ) (i : D) : q (ρ i) = q i := by
  apply (h.mem_iff (q i) _).mp
  apply (h.cycle (q i)).pow_mem ((h.mem_iff _ _).mpr rfl) 1

 theorem source_inverse (h : PortSystem q p ρ) (i : D) : q (ρ⁻¹ i) = q i := by
  simpa using (h.source_rotate (ρ⁻¹ i)).symm

 theorem source_pow (h : PortSystem q p ρ) (i : D) (j : ℕ) : q ((ρ ^ j) i) = q i := by
  exact (h.mem_iff (q i) _).mp ((h.cycle _).pow_mem ((h.mem_iff _ _).mpr rfl) j)

 theorem source_inv_pow (h : PortSystem q p ρ) (i : D) (j : ℕ) :
    q ((ρ⁻¹ ^ j) i) = q i := by
  exact (h.mem_iff (q i) _).mp ((h.cycle _).inv_pow_mem ((h.mem_iff _ _).mpr rfl) j)

 theorem source_face_inverse (h : PortSystem q p ρ) {α φ : Equiv.Perm D}
    (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ) (i : D) :
    q (φ.symm i) = q (α i) := by
  have he : φ.symm i = ρ⁻¹ (α i) := by
    apply φ.injective
    simp [hφ, Equiv.Perm.mul_apply, hα]
  rw [he, h.source_inverse]

 theorem fiber_sum [Fintype D] [DecidableEq D] [DecidableEq V]
    (h : PortSystem q p ρ) {R : Type*} [AddCommMonoid R] (f : D → R) (v : V) :
    (∑ i : D, if q i = v then f i else 0) = ((p v).map f).sum := by
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun i : D => q i = v) = (p v).toFinset := by
    ext i
    simp [h.mem_iff]
  rw [he, List.sum_toFinset f (h.cycle v).nodup]

 theorem weight_as_rotation [DecidableEq D] {N : ℕ} {q : D → Option (Fin N)}
    {p : Option (Fin N) → List D} (h : PortSystem q p ρ)
    {α φ : Equiv.Perm D} (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ)
    {v : Fin N} {i : D} (hi : q i = some v) :
    Submission.Obl.RankFaceCurvature.weight q φ i =
      if φ (φ i) = i then 0 else if q (α i) = none then
        (if q (α (ρ i)) = none then 1 else 1 / 2)
      else if q (α (ρ i)) = none then 1 / 2 else 1 / 3 := by
  rw [Submission.Obl.RankFaceCurvature.weight,
    if_neg (by rw [hi]; exact Option.some_ne_none _), h.source_face_inverse hα hφ]
  simp only [hφ, Equiv.Perm.mul_apply]

 theorem fiber_weight [Fintype D] [DecidableEq D] {N : ℕ}
    {q : D → Option (Fin N)} {p : Option (Fin N) → List D}
    (h : PortSystem q p ρ) {α φ : Equiv.Perm D}
    (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ) (v : Fin N) :
    (∑ i : D, if q i = some v then
      Submission.Obl.RankFaceCurvature.weight q φ i else 0) =
    ((p (some v)).map (fun i =>
      if φ (φ i) = i then (0 : ℝ) else if q (α i) = none then
        (if q (α (ρ i)) = none then 1 else 1 / 2)
      else if q (α (ρ i)) = none then 1 / 2 else 1 / 3)).sum := by
  rw [h.fiber_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact h.weight_as_rotation hα hφ ((h.mem_iff _ _).mp hi)

/-- Inner simplicity forces both edges of an inner bigon to end at the outer vertex. -/
 theorem bigon_outer {N : ℕ} [Fintype D] [DecidableEq D]
    {q : D → Option (Fin N)} {p : Option (Fin N) → List D}
    (h : PortSystem q p ρ) {α φ : Equiv.Perm D}
    (hα : ∀ i, α (α i) = i) (hφ : φ = α * ρ)
    (hsimple : ∀ v w : Fin N,
      (Finset.univ.filter (fun i : D => q i = some v ∧ q (α i) = some w)).card ≤
        if v = w then 0 else 1)
    (hlarge : ∀ v : Fin N, 2 ≤ (p (some v)).length)
    {v : Fin N} {i : D} (hi : q i = some v) (hb : φ (φ i) = i) :
    q (α i) = none ∧ q (φ i) = none := by
  have he : ρ (φ i) = α i := by
    simpa only [hφ, Equiv.Perm.mul_apply] using bigon_rotation hα hφ hb
  have hsame : q (φ i) = q (α i) := by
    rw [← he, h.source_rotate]
  have houter : q (α i) = none := by
    cases hw : q (α i) with
    | none => rfl
    | some w =>
      exfalso
      have hcard :
          (Finset.univ.filter (fun a : D => q a = some v ∧ q (α a) = some w)).card ≤ 1 :=
        (hsimple v w).trans (by split_ifs <;> omega)
      have hmem₁ : i ∈ Finset.univ.filter
          (fun a : D => q a = some v ∧ q (α a) = some w) := by simp [hi, hw]
      have hmem₂ : ρ i ∈ Finset.univ.filter
          (fun a : D => q a = some v ∧ q (α a) = some w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(h.source_rotate i).trans hi,
          (show q (α (ρ i)) = q (φ i) by rw [hφ, Equiv.Perm.mul_apply]).trans
            (hsame.trans hw)⟩
      have heq : i = ρ i := Finset.card_le_one.mp hcard i hmem₁ (ρ i) hmem₂
      exact (h.cycle (some v)).ne_fixed (by have := hlarge v; omega)
        ((h.mem_iff _ _).mpr hi) heq.symm
  exact ⟨houter, hsame.trans houter⟩

end PortSystem

end Submission.Obl.RankBigonMatching
