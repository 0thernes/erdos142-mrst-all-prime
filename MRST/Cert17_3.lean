/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 3/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_3 : List (Nat × Nat × List Part) := [
  (2, 7, [(0, 2, 1), (2, 1, 2), (3, 4, 1), (7, 1, 2), (8, 8, 1)]),
  (5, 13, [(14, 2, 1), (13, 1, 2), (6, 7, 1), (5, 1, 2), (0, 5, 1)]),
  (5, 12, [(13, 3, 1), (12, 1, 2), (6, 6, 1), (5, 1, 2), (0, 5, 1)]),
  (7, 9, [(10, 6, 1), (9, 1, 2), (8, 1, 1), (7, 1, 2), (0, 7, 1)]),
  (0, 9, [(10, 6, 1), (9, 1, 2), (1, 8, 1), (0, 1, 2)])
]

theorem shard_3_ok : checkBatch 17 shard_3 = true := by decide +kernel

end MRST.Cert17
