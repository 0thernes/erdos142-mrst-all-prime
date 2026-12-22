/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 1/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_1 : List (Nat × Nat × List Part) := [
  (2, 9, [(0, 2, 1), (2, 1, 2), (3, 6, 1), (9, 1, 2), (10, 8, 1)]),
  (7, 10, [(11, 7, 1), (10, 1, 2), (8, 2, 1), (7, 1, 2), (0, 7, 1)]),
  (8, 13, [(14, 4, 1), (13, 1, 2), (9, 4, 1), (8, 1, 2), (0, 8, 1)])
]

theorem shard_1_ok : checkBatch 19 shard_1 = true := by decide +kernel

end MRST.Cert19
