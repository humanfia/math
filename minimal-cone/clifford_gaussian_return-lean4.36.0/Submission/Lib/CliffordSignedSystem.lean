import Submission.Lib.CliffordSignedSystem.Product

/-! # The prescribed equation in the signed height and weighted gradient estimates

* `equation` has the ordinary elliptic symbol on B = T A (`matrix_eq`),
  even on the axis. The remainder `lower` uses only A, the first jet of
  B and the three terms q Aᵢ Aⱼ. The same equation is stationary under
  a driven variation (`stationary`).
* `transfer` controls each jet of A by one jet of B on the angular segment.
* `weighted_of_segment` controls the n+1 derivative of q Aᵢ Aⱼ by five
  times the order n Leibniz sum for the Hessian of B on this segment.
  `weighted_size` keeps any sharper bounds on A itself.
* `weighted_vary` and `vary_size` give the corresponding variation and
  its derivative bound.
-/
