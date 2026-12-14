${
  $d b A $.
  $d b F $.
  $d c A $.
  $d c F $.
  $d d A $.
  $d d F $.
  $d u A $.
  $d u F $.
  $d v A $.
  $d v F $.
  $d y A $.
  $d y F $.
  $d z A $.
  $d z F $.
  $d t A $.
  $d t F $.
  $d r A $.
  $d r F $.
  $d k A $.
  $d k F $.
  $d n A $.
  $d n F $.
  $d s A $.
  $d s F $.
  $d m A $.
  $d m F $.
  $d b c d u v y z t r k n s m $.
  $d b ph $.
  $d c ph $.
  $d d ph $.
  $d i ph $.
  $d i A $.
  $d i F $.
  $d i y $.
  $d i z $.
  $d i b $.
  $d i c $.
  $d i d $.
  $d i t $.
  $d i u $.
  $d i v $.
  $d i r $.
  $d i k $.
  $d i m $.
  $d i n $.
  $d i s $.
  rmestnorm.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmestnorm.d $e |- ( ph -> ( A C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. A
    /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) $.
  rmestnorm.f $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmestnorm.c $e |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e.
    Comp -> E. d e. ~P A ( ( ( TopOpen ` CCfld ) |`t d ) e. Comp /\ E. c e.
    RR+ A. t e. RR+ A. u e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) |
    ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } A. v e. { r e. ( ( 0 ( ball `
    ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } (
    A. y e. d ( abs ` ( ( u ` y ) - ( v ` y ) ) ) < t -> A. z e. b ( abs ` ( (
    ( CC _D u ) ` z ) - ( ( CC _D v ) ` z ) ) ) < ( c x. t ) ) ) ) ) $.
  $( The derivative estimate supplies equicontinuity. Use a countable dense
    set, a diagonal subsequence, and compactness to obtain a complex-valued
    limit. $)
  rmestnormal $p |- ( ph -> E. k E. s e. ( CC ^m A ) ( ( k : NN --> NN /\ A. n
    e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) ) /\ A. b e. ~P A
    ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( F o. k ) `
    m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) ) $=
    wph vz cA vi vk vm vn cF vs vr vb vc rmestnorm.o rmestnorm.f wph vy vz vv
      vu vt cA vi cF vr vb vc vd rmestnorm.o wph cA cc0 c1 cabs cmin ccom cbl
      cfv co wss cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel
      rmestnorm.d simp2d rmestnorm.f rmestnorm.c rmest rmblnormdv $.
$}
