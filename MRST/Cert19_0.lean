/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 0/12 for prime p = 19 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert19
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_0 : List (Nat × Nat × List Part) := [
  (4, 13, [(14, 4, 1), (13, 1, 2), (5, 8, 1), (4, 1, 2), (0, 4, 1)]),
  (8, 12, [(13, 5, 1), (12, 1, 2), (9, 3, 1), (8, 1, 2), (0, 8, 1)]),
  (7, 13, [(14, 4, 1), (13, 1, 2), (8, 5, 1), (7, 1, 2), (0, 7, 1)])
]

theorem shard_0_ok : checkBatch 19 shard_0 = true := by decide +kernel

end MRST.Cert19
