/-
  ReinsuranceLean

  Formally verified reinsurance contract mechanics in Lean 4.

  Re-exports the whole library:

  * `ReinsuranceLean.Basic`      -- basis points, loss events, treaty state, the
                                    typed subjectivity boundary.
  * `ReinsuranceLean.XoL`        -- excess-of-loss layers, towers, hours clause.
  * `ReinsuranceLean.QuotaShare` -- quota-share cession and sliding-scale
                                    commission.
  * `ReinsuranceLean.Proofs`     -- the verified invariants.
  * `ReinsuranceLean.Examples`   -- a three-layer Property Cat tower and worked
                                    `#eval` runs.

  Every theorem is closed by the kernel: no unproved placeholders, no added
  assumptions, no compiler-trust shortcuts. Arithmetic is exact `Nat`
  throughout; there is no floating-point arithmetic in the library.
-/
import ReinsuranceLean.Basic
import ReinsuranceLean.XoL
import ReinsuranceLean.QuotaShare
import ReinsuranceLean.Proofs
import ReinsuranceLean.Examples
