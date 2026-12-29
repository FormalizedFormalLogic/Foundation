module

public import Foundation.ProvabilityLogic.Kripke.Rank
public import Mathlib.Data.Fintype.Option

/-!
# Root extension
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Kripke

open Model Model.World

variable {κ α : Type*} [Nonempty κ]

namespace RootedModel

variable (M : RootedModel κ α)

/-- A new root below the old one, forcing the same atoms as the old root. -/
def extendRoot : RootedModel (Option κ) α where
  Rel' x y := match x, y with
    | some x, some y => M.Rel x y
    | none, some _ => True
    | _, none => False
  Val' x a := match x with
    | some x => M x a
    | none => M M.root a
  root := none
  root_rel x hx := by grind

namespace extendRoot

variable {M} {x y : M.World} {A : Formula α}

@[simp, grind =] lemma rel_some_some : (M.extendRoot.Rel (some x) (some y)) ↔ M.Rel x y := Iff.rfl

@[simp, grind .] lemma rel_none_some : M.extendRoot.Rel none (some x) := trivial

@[simp, grind .] lemma not_rel_none {x : M.extendRoot.World} : x ⊀ none := by
  rcases x with _ | _ <;> exact id

instance [IsTrans _ M.Rel] : IsTrans _ M.extendRoot.Rel where
  trans x y z := by
    rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    simp only [rel_some_some, rel_none_some, not_rel_none, IsEmpty.forall_iff, implies_true,
      forall_const];
    exact IsTrans.trans _ _ _

instance [Std.Irrefl M.Rel] : Std.Irrefl M.extendRoot.Rel where
  irrefl x := by
    rcases x with _ | x;
    exacts [not_rel_none, Std.Irrefl.irrefl (r := M.Rel) x]

instance [IsConverseWellFounded _ M.Rel] : IsConverseWellFounded _ M.extendRoot.Rel where
  cwf := by
    have hsome : ∀ x : M.World, Acc (flip M.extendRoot.Rel) (some x) := by
      intro x;
      induction x using WellFounded.induction IsConverseWellFounded.cwf (r := flip M.Rel) with
      | h x ih =>
        constructor;
        rintro (_ | y) h;
        · exact absurd h not_rel_none;
        · exact ih y h;
    constructor;
    rintro (_ | x);
    · constructor;
      rintro (_ | y) h;
      · exact absurd h not_rel_none;
      · exact hsome y;
    · exact hsome x;

instance [M.IsGL] : M.extendRoot.IsGL where

instance [Fintype M.World] : Fintype M.extendRoot.World := inferInstanceAs (Fintype (Option κ))

@[simp, grind =]
lemma forces_some : some x ⊩[M.extendRoot.toModel] A ↔ x ⊩ A := by
  induction A generalizing x with
  | atom | falsum => rfl;
  | imp A B ihA ihB => exact imp_congr ihA ihB;
  | box A ih =>
    constructor;
    · exact fun h y Rxy ↦ ih.mp (h (some y) Rxy);
    · rintro h (_ | y) Rxy;
      exacts [absurd Rxy not_rel_none, ih.mpr (h y Rxy)]

lemma forces_atom_of_rel {a : α} (ha : ∀ {x y : M.World}, x ≺ y → x ⊩ .atom a → y ⊩ .atom a)
    {x y : M.extendRoot.World} (hxy : x ≺ y) (hx : x ⊩ .atom a) : y ⊩ .atom a := by
  match x, y with
  | _, none => exact absurd hxy not_rel_none;
  | some x, some y => exact ha hxy hx;
  | none, some y =>
    rcases eq_or_ne y M.root with rfl | hy;
    · exact hx;
    · exact ha (M.root_rel y hy) hx;

lemma relItr_some_iff {n : ℕ} {y : M.extendRoot.World} :
    M.extendRoot.RelItr n (some x) y ↔ ∃ y', y = some y' ∧ M.RelItr n x y' := by
  induction n generalizing x with
  | zero => simp [eq_comm];
  | succ n ih =>
    simp only [Model.relItr_succ];
    constructor;
    · rintro ⟨(_ | z), Rxz, Rzy⟩;
      · exact absurd Rxz not_rel_none;
      grind
    · rintro ⟨y', rfl, z, Rxz, Rzy⟩;
      exact ⟨some z, Rxz, ih.mpr ⟨y', rfl, Rzy⟩⟩;

variable [Fintype M.World] [M.IsGL]

lemma rank_some :
    Model.World.rank (M := M.extendRoot.toModel) (some x) =
      Model.World.rank (M := M.toModel) x := by
  apply eq_of_forall_gt_iff;
  intro n;
  simp only [Model.rank_lt_iff, notRelItr_iff, relItr_some_iff];
  grind;

lemma height_extendRoot : M.extendRoot.height = M.height + 1 := by
  apply le_antisymm;
  · apply cwfHeight_le;
    rintro (_ | y) h;
    · exact absurd h not_rel_none;
    · have := rank_some (M := M) (x := y);
      have := RootedModel.rank_le_height (M := M) (x := y);
      grind [Model.World.rank];
  · exact Nat.succ_le_of_lt <| lt_cwfHeight (b := some M.root) trivial <| by
      have := rank_some (M := M) (x := M.root);
      grind [RootedModel.height, Model.World.rank];

end extendRoot

end RootedModel

end FFL.ProvabilityLogic.Kripke

end
