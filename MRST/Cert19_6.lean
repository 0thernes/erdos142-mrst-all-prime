/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 6/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_6 : List (Nat × Nat × List Part) := [
  (3, 9, [(0, 3, 1), (3, 1, 2), (4, 5, 1), (9, 1, 2), (10, 8, 1)]),
  (6, 10, [(11, 7, 1), (10, 1, 2), (7, 3, 1), (6, 1, 2), (0, 6, 1)]),
  (8, 14, [(15, 3, 1), (14, 1, 2), (9, 5, 1), (8, 1, 2), (0, 8, 1)]),
  (8, 9, [(10, 8, 1), (9, 1, 2), (8, 1, 2), (0, 8, 1)])
]

theorem shard_6_ok : checkBatch 19 shard_6 = true := by decide +kernel

end MRST.Cert19
