/-
Copyright (c) 2026 The STFspec Contributors. Licensed under Apache-2.0 OR MIT.
-/

import STFSpec.Block

/-!
# Raw block accumulator controls

Check the entire guided product through the Block facade for an arbitrary type constructor.
Spec guidance: `STFSpec/informal/modules/EthBlock.md` §§3–5 and 7.
-/

namespace STFSpec.Conformance.Block.BlockAccControls

open STFSpec.Block

variable {m : Type → Type}

private def pack (output : BlockOutput) (state : STFSpec.State.BlockState m)
    (builder : BalBuilder) : BlockAcc m :=
  (output, state, builder)

private theorem components (output : BlockOutput) (state : STFSpec.State.BlockState m)
    (builder : BalBuilder) :
    let acc := pack output state builder
    acc.1 = output ∧ acc.2.1 = state ∧ acc.2.2 = builder :=
  ⟨rfl, rfl, rfl⟩

private theorem reconstruct (acc : BlockAcc m) :
    pack acc.1 acc.2.1 acc.2.2 = acc := by
  fail_if_success have : Monad m := inferInstance
  rfl

end STFSpec.Conformance.Block.BlockAccControls
