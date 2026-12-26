/-
  foundation/KernelRepresentationObstruction.lean
  Universal Obstruction of Ungrounded-Origin / One-Way Successor Kernels
  Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)
-/

namespace FoundationObstruction

structure SuccessorCarrier (C : Type u) where
  zero         : C
  succ         : C → C
  succ_inj     : ∀ {a b : C}, succ a = succ b → a = b
  zero_ne_succ : ∀ a : C, zero ≠ succ a

def natSuccessorCarrier : SuccessorCarrier Nat where
  zero         := 0
  succ         := Nat.succ
  succ_inj     := Nat.succ.inj
  zero_ne_succ := fun _ h => Nat.noConfusion h

structure EnclosedRelationalSpace (S : Type v) where
  step            : S → S
  pred_exists     : ∀ x : S, ∃ y : S, step y = x
  inv             : S → S
  inv_invol       : ∀ x : S, inv (inv x) = x
  witness         : S
  witness_nontriv : inv witness ≠ witness

structure OrientedSpace (S : Type v) where
  inv             : S → S
  inv_invol       : ∀ x : S, inv (inv x) = x
  witness         : S
  witness_nontriv : inv witness ≠ witness

theorem peano_origin_obstruction
    {S : Type v} {C : Type u}
    (E : EnclosedRelationalSpace S) (K : SuccessorCarrier C)
    (proj : S → C)
    (h_step : ∀ x : S, proj (E.step x) = K.succ (proj x)) :
    ∀ x : S, proj x ≠ K.zero := by
  intro x hzero
  obtain ⟨y, hy⟩ := E.pred_exists x
  have h1 : proj (E.step y) = K.succ (proj y) := h_step y
  rw [hy, hzero] at h1
  exact K.zero_ne_succ (proj y) h1

theorem no_surjective_peano_representation
    {S : Type v}
    (E : EnclosedRelationalSpace S)
    (proj : S → Nat)
    (h_step : ∀ x : S, proj (E.step x) = Nat.succ (proj x)) :
    ¬ (∀ n : Nat, ∃ x : S, proj x = n) := by
  intro hsurj
  obtain ⟨x₀, hx₀⟩ := hsurj 0
  exact peano_origin_obstruction E natSuccessorCarrier proj h_step x₀ hx₀

theorem no_faithful_orientation_embedding
    {S : Type v} {C : Type u}
    (E : EnclosedRelationalSpace S)
    (proj : S → C)
    (h_inv : ∀ x : S, proj (E.inv x) = proj x) :
    (¬ ∀ x y : S, proj x = proj y → x = y) ∧
    (¬ ∃ lift : C → S, ∀ x : S, lift (proj x) = x) := by
  have hnot_inj : ¬ ∀ x y : S, proj x = proj y → x = y := by
    intro hinj
    exact E.witness_nontriv (hinj (E.inv E.witness) E.witness (h_inv E.witness))
  refine ⟨hnot_inj, ?_⟩
  rintro ⟨lift, hsec⟩
  apply hnot_inj
  intro x y hxy
  have hlift : lift (proj x) = lift (proj y) := congrArg lift hxy
  rw [hsec x, hsec y] at hlift
  exact hlift

theorem no_faithful_orientation_embedding_oriented
    {S : Type v} {C : Type u}
    (O : OrientedSpace S) (_K : SuccessorCarrier C)
    (proj : S → C)
    (h_inv : ∀ x : S, proj (O.inv x) = proj x) :
    ¬ (∀ x y : S, proj x = proj y → x = y) := by
  intro hinj
  exact O.witness_nontriv (hinj (O.inv O.witness) O.witness (h_inv O.witness))

theorem no_faithful_carrier_section
    {S : Type v} {C : Type u}
    (O : OrientedSpace S) (K : SuccessorCarrier C)
    (proj : S → C)
    (h_inv : ∀ x : S, proj (O.inv x) = proj x) :
    ¬ ∃ lift : C → S, ∀ x : S, lift (proj x) = x := by
  rintro ⟨lift, hsec⟩
  apply no_faithful_orientation_embedding_oriented O K proj h_inv
  intro x y hxy
  have hlift : lift (proj x) = lift (proj y) := congrArg lift hxy
  rw [hsec x, hsec y] at hlift
  exact hlift

theorem nat_cannot_faithfully_lift_oriented_math
    {S : Type v} (O : OrientedSpace S)
    (proj : S → Nat)
    (h_inv : ∀ x : S, proj (O.inv x) = proj x) :
    (¬ ∀ x y : S, proj x = proj y → x = y) ∧
    (¬ ∃ lift : Nat → S, ∀ x : S, lift (proj x) = x) :=
  ⟨no_faithful_orientation_embedding_oriented O natSuccessorCarrier proj h_inv,
   no_faithful_carrier_section O natSuccessorCarrier proj h_inv⟩

#print axioms peano_origin_obstruction
#print axioms no_surjective_peano_representation
#print axioms no_faithful_orientation_embedding
#print axioms no_faithful_orientation_embedding_oriented
#print axioms nat_cannot_faithfully_lift_oriented_math

end FoundationObstruction