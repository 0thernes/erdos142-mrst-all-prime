/- SPDX-License-Identifier: Apache-2.0
   Pure-kernel MRST certificate shard 11/12 for prime p = 17 (zero native_decide). -/
module

public import MRST.MiddleKernel

@[expose] public section

namespace MRST.Cert17
open MRST.MiddleKernel

set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 65536

def shard_11 : List (Nat × Nat × List Part) := [
  (3, 8, [(0, 3, 1), (3, 1, 2), (4, 4, 1), (8, 1, 2), (9, 7, 1)]),
  (4, 7, [(0, 4, 1), (4, 1, 2), (5, 2, 1), (7, 1, 2), (8, 8, 1)]),
  (5, 9, [(10, 6, 1), (9, 1, 2), (6, 3, 1), (5, 1, 2), (0, 5, 1)]),
  (5, 10, [(11, 5, 1), (10, 1, 2), (6, 4, 1), (5, 1, 2), (0, 5, 1)]),
  (7, 15, [(0, 7, 1), (7, 1, 2), (8, 7, 1), (15, 1, 2)])
]

theorem shard_11_ok : checkBatch 17 shard_11 = true := by decide +kernel

end MRST.Cert17
