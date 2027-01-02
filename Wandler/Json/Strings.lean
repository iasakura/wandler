/-
The strings of a JSON text that Wandler reads are UTF-8.

`Request.utf8_of_get`: so is the string that is the value of a member of the body. An application that puts such
a string into a response needs this to show that the response is a JSON text (`Json.WellFormed.string`).
-/
module

public import Wandler.Json.Http
public import Wandler.Json.Meaning

@[expose] public section

namespace Wandler

open Rfc3629 Rfc8259

theorem Rfc8259.isCharacter_of_characters {text : Bytes} {chars : List Char} (isChars : IsChars text chars)
    {found : List Nat} (stands : characters chars = some found) : ∀ c ∈ found, IsCharacter c := by
  induction chars using characters.induct generalizing text found with
  | case1 => cases stands; nofun
  | case2 character rest ih =>
    cases isChars with | cons isChar isRest =>
    cases isChar with | unescaped _ isCharacter =>
    obtain ⟨more, same, rfl⟩ := Option.map_eq_some_iff.1 stands
    exact List.forall_mem_cons.2 ⟨isCharacter, ih isRest same⟩
  | case3 character rest ih =>
    cases isChars with | cons isChar isRest =>
    cases isChar with | escaped mem =>
    obtain ⟨more, same, rfl⟩ := Option.map_eq_some_iff.1 stands
    refine List.forall_mem_cons.2 ⟨?_, ih isRest same⟩
    have all : ∀ pair ∈ escapes, IsCharacter pair.2 := by decide
    exact all _ mem
  | case4 high low rest isPair ih =>
    cases isChars with | cons _ isRest =>
    cases isRest with | cons _ isRest =>
    rw [characters, ite_eq_left isPair] at stands
    obtain ⟨more, same, rfl⟩ := Option.map_eq_some_iff.1 stands
    refine List.forall_mem_cons.2 ⟨?_, ih isRest same⟩
    obtain ⟨⟨_, _⟩, _, _⟩ := isPair
    unfold IsCharacter
    omega
  | case5 high low rest notPair isCharacter ih =>
    cases isChars with | cons _ isRest =>
    rw [characters, ite_eq_right notPair, ite_eq_left isCharacter] at stands
    obtain ⟨more, same, rfl⟩ := Option.map_eq_some_iff.1 stands
    exact List.forall_mem_cons.2 ⟨isCharacter, ih isRest same⟩
  | case6 high low rest notPair notCharacter =>
    rw [characters, ite_eq_right notPair, ite_eq_right notCharacter] at stands; cases stands
  | case7 number rest notUnicode isCharacter ih =>
    cases isChars with | cons _ isRest =>
    rw [characters, ite_eq_left isCharacter] at stands
    · obtain ⟨more, same, rfl⟩ := Option.map_eq_some_iff.1 stands
      exact List.forall_mem_cons.2 ⟨isCharacter, ih isRest same⟩
    · exact notUnicode
  | case8 number rest notUnicode notCharacter =>
    rw [characters, ite_eq_right notCharacter] at stands
    · cases stands
    · exact notUnicode

theorem Rfc8259.isUtf8_stringText {text : Bytes} {chars : List Char} (isString : IsString text chars) :
    IsUtf8 (stringText chars) := by
  cases isString with | mk isChars =>
  unfold stringText
  cases stands : characters chars with
  | none => exact ⟨[], nofun, rfl⟩
  | some found => exact ⟨found, isCharacter_of_characters isChars stands, rfl⟩

theorem Rfc8259.isMember_of_mem {text : Bytes} {members : List Member} (are : IsMembers text members) :
    ∀ member ∈ members, ∃ part, IsMember part member := by
  induction members generalizing text with
  | nil => nofun
  | cons member members ih =>
    cases are with
    | one isMember => simpa using ⟨_, isMember⟩
    | more isMember _ rest => exact List.forall_mem_cons.2 ⟨⟨_, isMember⟩, ih rest⟩

/-- A member of an accepted text whose value is a string has one in UTF-8. -/
theorem Json.IsText.utf8_of_get {depth : Nat} {text : Bytes} {json : Json} (isText : Json.IsText depth text json)
    {name value : Bytes} (got : (json.get name).string? = some value) : IsUtf8 value := by
  obtain ⟨tree, isText, -, rfl⟩ := isText
  cases isText with | mk _ isValue _ =>
  cases isValue with
  | object isObject =>
    rename_i members
    have each : ∀ member ∈ members, ∃ part, IsMember part member := by
      cases isObject with
      | empty => nofun
      | members _ are _ => exact isMember_of_mem are
    have found : ∀ members : List Member, (∀ member ∈ members, ∃ part, IsMember part member) →
        ∀ json, (membersToJson members).lookup name = some json → json.string? = some value → IsUtf8 value := by
      intro members
      induction members with
      | nil => intro _ json found; simp [membersToJson] at found
      | cons member members ih =>
        intro each json found isString
        obtain ⟨memberName, tree⟩ := member
        rw [membersToJson, List.lookup_cons] at found
        split at found
        · cases found
          obtain ⟨_, isMember⟩ := each _ List.mem_cons_self
          cases isMember with | mk _ _ isValue =>
          cases isValue with
          | string isString' =>
            rw [Value.toJson] at isString
            cases isString
            exact isUtf8_stringText isString'
          | _ => rw [Value.toJson] at isString; cases isString
        · exact ih (fun member mem => each member (List.mem_cons_of_mem _ mem)) json found isString
    rw [Value.toJson] at got
    unfold Json.get Json.lookup at got
    dsimp only at got
    cases here : (membersToJson members).lookup name with
    | none => rw [here] at got; cases got
    | some json => rw [here] at got; exact found members each json here got
  | _ => rw [Value.toJson] at got; cases got

/-- The string that is the value of the member `name` of a body that is a JSON object is UTF-8. -/
theorem Request.utf8_of_get {request : Request} {json : Json} (isJson : request.json = some json)
    {name value : Bytes} (got : (json.get name).string? = some value) : IsUtf8 value :=
  (Request.json_eq_some.1 isJson).2.utf8_of_get got

end Wandler
