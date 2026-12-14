${
  $d x A $.
  $d f A $.
  $d h A $.
  $d d A $.
  $d l A $.
  $d z A $.
  $d x f h d l z $.
  $d x ph $.
  $d f ph $.
  $d h ph $.
  rmpaired.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmpaired.sc $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmpaired.sub $e |- ( ph -> A C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmpaired.z $e |- ( ph -> 0 e. A ) $.
  rmpaired.cl $e |- ( ph -> A. x e. A ran ( h e. { d e. ( ( 0 ( ball ` ( abs
    o. - ) ) 1 ) ^m A ) | ( ( d ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. (
    ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0
    ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A )
    ) ) } |-> ( abs ` ( h ` x ) ) ) e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  $( A normalized simply connected open subdomain of the disk. Only scalar
    closedness remains beyond the domain conditions. The squaring cover is
    proved. $)
  rmpaired $p |- ( ph -> E. f ( f : A -1-1-onto-> { z e. CC | ( abs ` z ) < 1
    } /\ A C_ dom ( CC _D f ) /\ { z e. CC | ( abs ` z ) < 1 } C_ dom ( CC _D
    `' f ) ) ) $=
    wph vx vz cA vf vh vd vl rmpaired.op rmpaired.sc rmpaired.sub rmpaired.z
      vz cc cc0 csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn
      cdif crest co ccnfld ctopn cfv cc cc0 csn cdif crest co ccvm co wcel wph
      vz rmexsqcov a1i rmpaired.cl rmbounded $.
$}

${
  $d x A $.
  $d f A $.
  $d h A $.
  $d d A $.
  $d l A $.
  $d z A $.
  $d v A $.
  $d x f h d l z v $.
  rmbridge.embed $e |- ( ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A =/=
    (/) /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) -> E. v e. ( TopOpen `
    CCfld ) ( v C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A
    -1-1-onto-> v /\ A C_ dom ( CC _D f ) /\ v C_ dom ( CC _D `' f ) ) ) ) $.
  rmbridge.closed $e |- A. v e. ( TopOpen ` CCfld ) ( ( v C_ ( 0 ( ball ` (
    abs o. - ) ) 1 ) /\ 0 e. v /\ ( ( TopOpen ` CCfld ) |`t v ) e. SConn ) ->
    A. x e. v ran ( h e. { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m v ) | ( (
    d ` 0 ) = 0 /\ v C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` v ) ) ) } |-> ( abs ` ( h ` x
    ) ) ) e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  $( Conditional reduction of the precise mapping statement to initial
    embedding and scalar closedness. These are essential hypotheses, not
    additional axioms. $)
  rmbridge $p |- ( ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A =/= (/) /\
    ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) -> E. f ( f : A -1-1-onto-> { z
    e. CC | ( abs ` z ) < 1 } /\ A C_ dom ( CC _D f ) /\ { z e. CC | ( abs ` z
    ) < 1 } C_ dom ( CC _D `' f ) ) ) $=
    cA ccnfld ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest
      co csconn wcel wa wa vx vz vv cA vf vh vd vl cA ccnfld ctopn cfv wcel cA
      cc wpss cA c0 wne ccnfld ctopn cfv cA crest co csconn wcel wa simpll cA
      ccnfld ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest
      co csconn wcel simprr rmbridge.embed vz cc cc0 csn cdif vz cv c2 cexp co
      cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn cfv cc cc0
      csn cdif crest co ccvm co wcel cA ccnfld ctopn cfv wcel cA cc wpss wa cA
      c0 wne ccnfld ctopn cfv cA crest co csconn wcel wa wa vz rmexsqcov a1i
      vv cv cc0 c1 cabs cmin ccom cbl cfv co wss cc0 vv cv wcel ccnfld ctopn
      cfv vv cv crest co csconn wcel w3a vh cc0 vd cv cfv cc0 wceq vv cv cc vd
      cv cdv co cdm wss cc0 c1 cabs cmin ccom cbl cfv co cc vl cv cdv co cdm
      wss vl cv vd cv ccom cid vv cv cres wceq wa vl cc0 c1 cabs cmin ccom cbl
      cfv co cc0 c1 cabs cmin ccom cbl cfv co cmap co wrex w3a vd cc0 c1 cabs
      cmin ccom cbl cfv co vv cv cmap co crab vx cv vh cv cfv cabs cfv cmpt
      crn cioo crn ctg cfv ccld cfv wcel vx vv cv wral wi vv ccnfld ctopn cfv
      wral cA ccnfld ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv
      cA crest co csconn wcel wa wa rmbridge.closed a1i rmglobal $.
$}
