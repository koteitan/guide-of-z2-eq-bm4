import Z2BM4.Source.IntrinsicSourceTree

/-! # The commands of the programs of the guide

The upstream type of programs has the commands `call`, `alloc`,
`allocBatch`, `fresh`, `pack`, `unpack`, `first` and `next`. The programs of
the guide (Definition 4 of chapter 4) have only `call`, `alloc`,
`allocBatch`, `first` and `next`. `Plain c` says that `c` and every program
inside it use only these five commands. -/

namespace PaLeqPrss

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptor (Code)

/-- The program uses only the commands of rules (1)–(5) of Definition 4 of
chapter 4. -/
def Plain {I : Structure sig} {V : Nat} :
    {Γ : List (Item1IntrinsicDescriptor.Tag I)} → {d : Nat} → Code I V Γ d → Prop
  | _, _, .call .. => True
  | _, _, .alloc _ _ _ _ body next => (∀ p, Plain (body p)) ∧ Plain next
  | _, _, .allocBatch _ _ _ body after => (∀ i p, Plain (body i p)) ∧ Plain after
  | _, _, .fresh .. | _, _, .pack .. | _, _, .unpack .. => False
  | _, _, .first _ branch => ∀ y, Plain (branch y)
  | _, _, .next _ _ _ branch => ∀ y legal, Plain (branch y legal)

end PaLeqPrss
