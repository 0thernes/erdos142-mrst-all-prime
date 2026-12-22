/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 3/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_3 : List (Nat × Nat × List Part) := [
  (2, 11, [(0, 2, 1), (2, 1, 2), (3, 8, 1), (11, 1, 2), (12, 6, 1)]),
  (5, 10, [(11, 7, 1), (10, 1, 2), (6, 4, 1), (5, 1, 2), (0, 5, 1)]),
  (6, 12, [(13, 5, 1), (12, 1, 2), (7, 5, 1), (6, 1, 2), (0, 6, 1)]),
  (0, 9, [(10, 8, 1), (9, 1, 2), (1, 8, 1), (0, 1, 2)])
]

theorem shard_3_ok : checkBatch 19 shard_3 = true := by decide +kernel

end MRST.Cert19
