/*===============================================
  M.EIC037: Formal Methods For Critical Systems

  Project 2 

  Your name(s): 
  ===============================================*/

include "List.dfy"

import opened L = List

// The next three classes have a minimal class definition,
// for simplicity
class Address
  {
  constructor () {}
}

class Date
  {
  constructor () {}
}

class MessageId
  {
  constructor () {}
}

//==========================================================
//  Message
//==========================================================
class Message
  {
  var id: MessageId
  var content: string
  var priority: string
  var date: Date
  var sender: Address
  var recipients: seq<Address>
  var tags: set<string>

  constructor (s: Address, p: string)
    ensures fresh(id)
    ensures fresh(date)
    ensures content == ""
    ensures sender == s
    ensures recipients == []
    ensures priority == p
  {
    id := new MessageId();
    date := new Date();
    content := "";
    sender := s;
    recipients := [];
    priority := p;
  }

  method setPriority(p: string)
    modifies this
    ensures priority == p
  {
    priority := p;
  }

  method setContent(c: string)
    modifies this
    ensures content == c
    ensures {id, date, sender} == old({id, date, sender})
    ensures recipients == old(recipients)
  {
    content := c;
  }

  method setDate(d: Date)
    modifies this
    ensures date == d
    ensures {id, sender} == old({id, sender})
    ensures recipients == old(recipients)
    ensures content == old(content)
  {
    date := d;
  }

  method addRecipient(p: nat, r: Address)
    modifies this
    requires p < |recipients|
    ensures |recipients| == |old(recipients)| + 1
    ensures forall i :: 0 <= i < p ==> recipients[i] == old(recipients[i])
    ensures recipients[p] == r
    ensures forall i :: p < i < |recipients| ==> recipients[i] == old(recipients[i-1])
    ensures {id, date, sender} == old({id, date, sender})
    ensures content == old(content)
  {
    recipients := recipients[..p] + [r] + recipients[p..];
  }

  /*
    Adds a tag t to the message.
    Requires that t is not empty.
  */
  method addTag(t: string)
    modifies this
    requires t != ""
    ensures t in tags
    ensures tags == old(tags) + {t}
    ensures {id, date, sender} == old({id, date, sender})
    ensures content == old(content)
  {
    tags := tags + {t};
  }

  /*
    Removes tag t from the message.
    Requires that t is in the set of tags.
  */
  method removeTag(t: string)
    modifies this
    requires t in tags
    ensures tags == old(tags) - {t}
    ensures {id, date, sender} == old({id, date, sender})
    ensures content == old(content)
  {
    tags := tags - {t};
  }

}

//==========================================================
//  Mailbox
//==========================================================
//
// Each Mailbox has a name, which is a string.
// Its main content is a set of messages.
//
class Mailbox {
  var name: string
  var messages: set<Message>

  // Class invariant: All messages must be non-null
  //invariant forall m :: m in messages ==> m != null;

  // Creates an empty mailbox with name n
  constructor (n: string)
    ensures name == n
    ensures messages == {}
  {
    name := n;
    messages := {};
  }

  // Adds message m to the mailbox
  method add(m: Message)
    requires m !in messages
    requires m != null
    modifies this
    ensures messages == old(messages) + {m}
    ensures name == old(name)
  {
    messages := { m } + messages;
  }

  // Removes message m from mailbox
  // m need not be in the mailbox
  method remove(m: Message)
    requires m in messages
    modifies this
    ensures messages == old(messages) - {m}
    ensures name == old(name)
    decreases messages
  {
    messages := messages - { m };
  }

  // Empties the mailbox
  method empty()
    modifies this
    ensures messages == {}
    ensures name == old(name)
  {
    messages := {};
  }

  /*
    Searches messages in the mailbox by tag t.
    Returns a set of messages such that each message contains tag t.
  */
  method searchByTag(t: string) returns (results: set<Message>)
    requires t != ""
    ensures results == set m | m in messages && t in m.tags
  {
    results := set m | m in messages && t in m.tags;
  }

  /*    
    Removes tag t from all messages in the mailbox.
    If a message has no tags left, it is removed from the mailbox.
  */
  method removeTagFromAll(t: string)
    modifies this
    modifies messages
    requires t != ""
    ensures forall m :: m in messages ==> t !in m.tags
  {
    var msgs := messages;
    var seen := {};

    while |msgs| > 0
      invariant forall m: Message :: m in seen ==> t !in m.tags
      invariant seen + msgs == messages
      modifies msgs, seen, messages
      decreases |msgs|
    {
      var m :| m in msgs;

      if t in m.tags {
        m.removeTag(t);
      }

      msgs := msgs - {m};
      seen := seen + {m};
    }
  }
}


//==========================================================
//  MailApp
//==========================================================
class MailApp {
  // abstract field for user defined boxes
  ghost var userBoxes: set<Mailbox>

  // abstract function returning all system mailboxes in one set
  ghost function systemBoxes(): set<Mailbox>
    reads this
  { {inbox, drafts, trash, sent} }

  // the inbox, drafts, trash and sent are both abstract and concrete
  var inbox: Mailbox
  var drafts: Mailbox
  var trash: Mailbox
  var sent: Mailbox

  // userboxList implements userBoxes
  var userboxList: List<Mailbox>

  // Class invariant
  ghost predicate isValid()
    reads this
  {
    // replace each `true` by your formulation of the invariants
    // described below
    //----------------------------------------------------------
    // Abstract state invariants
    //----------------------------------------------------------
    // 1. all system mailboxes (inbox, ..., sent) are distinct
    |systemBoxes()| == 4

    //&& true
    // 2. none of the system mailboxes are in the set
    //    of user-defined mailboxes
    && (systemBoxes() * userBoxes == {})
    //----------------------------------------------------------
    // Abstract-to-concrete state invariants
    //----------------------------------------------------------
    // userBoxes is the set of mailboxes in userboxList
    && forall l :: l in elements(userboxList) ==> l in userBoxes && |userBoxes| == |elements(userboxList)|
  }

  constructor ()
    ensures fresh(inbox) && inbox.name == "Inbox"
    ensures fresh(drafts) && drafts.name == "Drafts"
    ensures fresh(trash) && trash.name == "Trash"
    ensures fresh(sent) && sent.name == "Sent"
    ensures inbox.messages == {} && drafts.messages == {} && trash.messages == {} && sent.messages == {}
    ensures len(userboxList) == 0
    ensures fresh(userBoxes)
  {
    inbox := new Mailbox("Inbox");
    drafts := new Mailbox("Drafts");
    trash := new Mailbox("Trash");
    sent := new Mailbox("Sent");
    userboxList := Nil;
    userBoxes := {};
  }

  // Deletes user-defined mailbox mb
  method deleteMailbox(mb: Mailbox)
    requires isValid()
    modifies this
    requires mb in elements(userboxList)
    ensures forall e :: e in elements(userboxList) ==> e != mb
    ensures isValid()
  {
    userboxList := remove(userboxList, mb);
    userBoxes := elements(userboxList);
  }

  // Adds a new mailbox with name n to set of user-defined mailboxes
  // provided that no user-defined mailbox has name n already
  method newMailbox(n: string)
    requires isValid()
    requires forall e :: e in elements(userboxList) ==> e.name != n
    modifies this
    ensures exists mb: Mailbox :: mb in userBoxes && mb.name == n && mb.messages == {}
    ensures exists e :: e in elements(userboxList) ==> e.name == n
    ensures isValid()
  {
    var mb := new Mailbox(n);
    userboxList := Cons(mb, userboxList);
    userBoxes := elements(userboxList);
  }
  

  // Adds a new message with sender s to the drafts mailbox
  method newMessage(s: Address, p: string)
    requires isValid()
    modifies drafts
    ensures |old(drafts.messages)| + 1 == |drafts.messages|
    ensures isValid()
    ensures exists nw: Message :: nw in drafts.messages
    ensures old(drafts.messages) == {} ==> exists nw: Message :: drafts.messages == {nw};
  {
    var m := new Message(s, p);
    drafts.add(m);
  }

  // Moves message m from mailbox mb1 to a different mailbox mb2
  method moveMessage (m: Message, mb1: Mailbox, mb2: Mailbox)
    requires isValid()
    requires m in mb1.messages && !(m in mb2.messages)
    modifies mb1, mb2
    ensures m in mb2.messages && !(m in mb1.messages)
    ensures isValid()
  {
    mb1.remove(m);
    mb2.add(m);
  }

  // Moves message m from non-null mailbox mb to the trash mailbox
  // provided that mb is not the trash mailbox
  method deleteMessage (m: Message, mb: Mailbox)
    requires isValid()
    requires m in mb.messages && m !in trash.messages
    modifies mb, trash
    ensures m !in mb.messages && m in trash.messages
    ensures isValid()
  {
    moveMessage(m, mb, trash);
  }

  // Moves message m from the drafts mailbox to the sent mailbox
  method sendMessage(m: Message)
    requires isValid()
    requires m in drafts.messages && m !in sent.messages
    modifies drafts, sent
    ensures m in sent.messages && m !in drafts.messages
    ensures isValid()
  {
    moveMessage(m, drafts, sent);
  }

  // Empties the trash mailbox
  method emptyTrash ()
    requires isValid()
    modifies trash
    ensures trash.messages == {}
    ensures isValid()
  {
    trash.empty();
  }

  method searchBySender(mb: Mailbox, a: Address) returns (results: set<Message>)
    requires isValid()
    ensures results == set m | m in mb.messages && m.sender == a
    ensures isValid()
  {
    results := set m | m in mb.messages && m.sender == a;
  }

  method moveAllMessages(from: Mailbox, to: Mailbox)
    requires isValid()
    requires from != to
    modifies from, to
    ensures from.messages == {}
    ensures to.messages == old(from.messages) + old(to.messages)
    ensures isValid()
  {
    var msgs := from.messages;
    while |msgs| > 0
      invariant msgs <= old(from.messages)
      invariant from.messages == msgs
      invariant (old(from.messages) - msgs) <= old(from.messages)
      invariant to.messages == old(to.messages) + (old(from.messages) - msgs)
      decreases |msgs|
    {
      var m :| m in msgs;

      from.remove(m);
      if m in to.messages {
        to.remove(m);
      }
      to.add(m);
      msgs := msgs - {m};
    }
  }
  /*
    Searches messages in mailbox mb by a set of tags.
    Returns a set of messages such that each message contains all the tags in the set.
  */
  method searchMessagesByTags(mb: Mailbox, tags: set<string>) returns (results: set<Message>)
    requires isValid()
    requires forall t :: t in tags ==> t != ""
    ensures results == set m | m in mb.messages && forall t :: t in tags ==> t in m.tags
    ensures isValid()
  {
    results := {};
    var seen := {};
    var msgs := mb.messages;

    while |msgs| > 0
      invariant results == set m: Message | m in seen && forall t :: t in tags ==> t in m.tags
      invariant seen + msgs == mb.messages
      decreases |msgs|
    {
      var m :| m in msgs;
      if forall t :: t in tags ==> t in m.tags {
        results := results + {m};
      }
      msgs := msgs - {m};
      seen := seen + {m};
    }
  }

  function getMailboxesTags(boxes: set<Mailbox>): set<string>
    requires isValid()
    reads this
    reads boxes
    reads set mb, m | mb in boxes && m in mb.messages :: m
    ensures getMailboxesTags(boxes) == set mb, m, t | mb in boxes && m in mb.messages && t in m.tags :: t
    ensures isValid()
  {
    set mb, m, t | mb in boxes && m in mb.messages && t in m.tags :: t
  }
}

// Test
/* Can be used to test your code. */

method test() {

  var ma := new MailApp();
  assert ma.inbox.name == "Inbox";
  assert ma.drafts.name == "Drafts";
  assert ma.trash.name == "Trash";
  assert ma.sent.name == "Sent";
  assert ma.inbox.messages == ma.drafts.messages ==
         ma.trash.messages ==
         ma.sent.messages == {};

  ma.newMailbox("students");
  assert exists mb: Mailbox :: mb in ma.userBoxes &&
                               mb.name == "students" &&
                               mb.messages == {};

  var s := new Address();
  ma.newMessage(s, "low");
  assert exists nw: Message :: ma.drafts.messages == {nw};
}
