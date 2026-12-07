import Submission.ForestRotation
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Submission.DefaultRotation

open scoped Classical Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Darts are the sigma type of a vertex and one of its neighbours. -/
def dartSigmaEquiv :
    (Σ v : V, G.neighborSet v) ≃ G.Dart where
  toFun z := ⟨(z.1, z.2.1), z.2.2⟩
  invFun d := ⟨d.fst, ⟨d.snd, d.adj⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cycle all neighbours of a vertex in an arbitrary finite order. -/
noncomputable def localRotation (v : V) :
    Equiv.Perm (G.neighborSet v) :=
  (Finset.univ : Finset (G.neighborSet v)).toList.formPerm

lemma localRotation_sameCycle (v : V)
    (x y : G.neighborSet v) :
    (localRotation G v).SameCycle x y := by
  classical
  by_cases hxy : x = y
  · exact hxy.sameCycle _
  let l := (Finset.univ : Finset (G.neighborSet v)).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hx : x ∈ l := by simp [l]
  have hy : y ∈ l := by simp [l]
  have hlen : 2 ≤ l.length := by
    have hcard : 1 < #(Finset.univ : Finset (G.neighborSet v)) :=
      Finset.one_lt_card_iff.2
        ⟨x, y, Finset.mem_univ _, Finset.mem_univ _, hxy⟩
    simp only [l, Finset.length_toList]
    omega
  exact
    (List.isCycle_formPerm hl hlen).sameCycle
      ((List.formPerm_apply_mem_ne_self_iff l hl x hx).2 hlen)
      ((List.formPerm_apply_mem_ne_self_iff l hl y hy).2 hlen)

/-- The disjoint product of all local vertex rotations. -/
noncomputable def sigmaRotation :
    Equiv.Perm (Σ v : V, G.neighborSet v) :=
  Equiv.Perm.sigmaCongrRight fun v => localRotation G v

/-- A canonical rotation permutation on the darts of any finite graph. -/
noncomputable def rotation : Equiv.Perm G.Dart :=
  (dartSigmaEquiv G).permCongr (sigmaRotation G)

@[simp]
lemma rotation_apply (d : G.Dart) :
    rotation G d =
      ⟨(d.fst, (localRotation G d.fst ⟨d.snd, d.adj⟩).1),
        (localRotation G d.fst ⟨d.snd, d.adj⟩).2⟩ :=
  rfl

lemma rotation_fst (d : G.Dart) :
    (rotation G d).fst = d.fst :=
  rfl

lemma sameCycle_rotation_of_fst_eq
    (d e : G.Dart) (hde : d.fst = e.fst) :
    (rotation G).SameCycle d e := by
  let x : G.neighborSet d.fst := ⟨d.snd, d.adj⟩
  let y : G.neighborSet d.fst :=
    ⟨e.snd, by
      rw [hde]
      exact e.adj⟩
  have hlocal :
      (localRotation G d.fst).SameCycle x y :=
    localRotation_sameCycle G d.fst x y
  obtain ⟨n, hn⟩ := hlocal.exists_nat_pow_eq
  refine ⟨(n : ℤ), ?_⟩
  have hpow :
      ((rotation G) ^ n) d =
        dartSigmaEquiv G
          ⟨d.fst, (localRotation G d.fst ^ n) x⟩ := by
    clear hn
    induction n with
    | zero =>
        rfl
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        rw [rotation_apply]
        apply SimpleGraph.Dart.ext
        apply Prod.ext
        · rfl
        · change
            ((localRotation G d.fst)
                ((localRotation G d.fst ^ n) x)).1 =
              ((localRotation G d.fst ^ (n + 1)) x).1
          rw [pow_succ', Equiv.Perm.mul_apply]
  rw [zpow_natCast, hpow, hn]
  apply SimpleGraph.Dart.ext
  simp [dartSigmaEquiv, y, hde]

/-- Every finite graph admits a rotation system.  Geometry will later
replace this arbitrary system by the one induced by its embedded arcs. -/
noncomputable def system :
    Submission.ForestRotation.RotationSystem G where
  rotation := rotation G
  fst_rotation := rotation_fst G
  sameCycle_of_fst_eq := sameCycle_rotation_of_fst_eq G

end Submission.DefaultRotation
