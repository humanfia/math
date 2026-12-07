import Submission.OffsetReduction
import Submission.ExpandedWitnessData

namespace Submission.FiniteCertificates

open Submission.OffsetReduction
open Submission.ExpandedWitnessData

def certificateChunkSize : ℕ := 512

def certificateChunkCount (bound : ℕ) : ℕ :=
  bound / certificateChunkSize + 1

theorem chunkIndex_lt (n bound : ℕ) (hn : n < bound) :
    n / certificateChunkSize < certificateChunkCount bound := by
  unfold certificateChunkCount
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hn))

theorem chunkRemainder_lt (n : ℕ) :
    n % certificateChunkSize < certificateChunkSize := by
  apply Nat.mod_lt
  norm_num [certificateChunkSize]

theorem chunk_decomposition (n : ℕ) :
    n / certificateChunkSize * certificateChunkSize +
        n % certificateChunkSize = n := by
  exact Nat.div_add_mod' n certificateChunkSize

/-- One block of already-decoded half-cover witnesses.  Keeping roots small
avoids repeatedly normalizing divisions of the packed recovery data. -/
def HalfRootChunkCertificate
    (a chunk : ℕ) (getRoots : ℕ → HalfRoots) : Prop :=
  let m := 6 * (2 * a + 1)
  ∀ j : Fin certificateChunkSize,
    let r := chunk * certificateChunkSize + j.val
    r < m →
      let w := getRoots r
      w.x ≤ a ∧ w.y ≤ a ∧ w.z ≤ a ∧
        (w.x ^ 3 + w.y ^ 3 + w.z ^ 3 +
            3 * ((a + 1) ^ 3 + a ^ 3)) % m = r

def HalfRootCertificate (a : ℕ) (getRoots : ℕ → HalfRoots) : Prop :=
  let m := 6 * (2 * a + 1)
  ∀ c : Fin (certificateChunkCount m),
    HalfRootChunkCertificate a c.val getRoots

theorem hasHalfCubeCover_of_root_certificate
    (a : ℕ) (getRoots : ℕ → HalfRoots)
    (h : HalfRootCertificate a getRoots) :
    HasHalfCubeCover a := by
  intro n
  have hmpos : 0 < 6 * (2 * a + 1) := by positivity
  let r : Fin (6 * (2 * a + 1)) :=
    ⟨n % (6 * (2 * a + 1)), Nat.mod_lt _ hmpos⟩
  let c : Fin (certificateChunkCount (6 * (2 * a + 1))) :=
    ⟨r.val / certificateChunkSize,
      chunkIndex_lt r.val (6 * (2 * a + 1)) r.isLt⟩
  let j : Fin certificateChunkSize :=
    ⟨r.val % certificateChunkSize, chunkRemainder_lt r.val⟩
  have hdecomp :
      c.val * certificateChunkSize + j.val = r.val := by
    exact chunk_decomposition r.val
  have hr := h c j
  dsimp only at hr
  rw [hdecomp] at hr
  have hr := hr r.isLt
  let w := getRoots r.val
  change
    w.x ≤ a ∧ w.y ≤ a ∧ w.z ≤ a ∧
      (w.x ^ 3 + w.y ^ 3 + w.z ^ 3 +
          3 * ((a + 1) ^ 3 + a ^ 3)) %
        (6 * (2 * a + 1)) = r.val at hr
  obtain ⟨hx, hy, hz, hres⟩ := hr
  refine ⟨w.x, w.y, w.z, hx, hy, hz, ?_⟩
  rw [Nat.ModEq]
  simpa only [r] using hres

def eightRootsGet (w : EightRoots) (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => w.r0
  | 1 => w.r1
  | 2 => w.r2
  | 3 => w.r3
  | 4 => w.r4
  | 5 => w.r5
  | 6 => w.r6
  | _ => w.r7

def eightRootsCubeSum (w : EightRoots) : ℕ :=
  ∑ i : Fin 8, (eightRootsGet w i) ^ 3

def nineRootsGet (w : NineRoots) (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => w.r0
  | 1 => w.r1
  | 2 => w.r2
  | 3 => w.r3
  | 4 => w.r4
  | 5 => w.r5
  | 6 => w.r6
  | 7 => w.r7
  | _ => w.r8

def nineRootsCubeSum (w : NineRoots) : ℕ :=
  ∑ i : Fin 9, (nineRootsGet w i) ^ 3

def LowEightRootChunkCertificate
    (bound chunk : ℕ) (getRoots : ℕ → EightRoots) : Prop :=
  ∀ j : Fin certificateChunkSize,
    let n := chunk * certificateChunkSize + j.val
    n < bound → n ≠ 23 → n ≠ 239 →
      eightRootsCubeSum (getRoots n) = n

def LowEightRootCertificate
    (bound : ℕ) (getRoots : ℕ → EightRoots) : Prop :=
  ∀ c : Fin (certificateChunkCount bound),
    LowEightRootChunkCertificate bound c.val getRoots

theorem eightCubesBelow_of_root_certificate
    (bound : ℕ) (getRoots : ℕ → EightRoots)
    (h : LowEightRootCertificate bound getRoots)
    (n : ℕ) (hn : n < bound) (hn23 : n ≠ 23) (hn239 : n ≠ 239) :
    LeanEval.NumberTheory.IsSumOfCubes 8 n := by
  let c : Fin (certificateChunkCount bound) :=
    ⟨n / certificateChunkSize, chunkIndex_lt n bound hn⟩
  let j : Fin certificateChunkSize :=
    ⟨n % certificateChunkSize, chunkRemainder_lt n⟩
  have hdecomp : c.val * certificateChunkSize + j.val = n := by
    exact chunk_decomposition n
  have hj := h c j
  dsimp only at hj
  rw [hdecomp] at hj
  have hj := hj hn hn23 hn239
  let w := getRoots n
  exact ⟨eightRootsGet w, hj⟩

end Submission.FiniteCertificates
