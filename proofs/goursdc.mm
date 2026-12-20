
${
  $d A x $.
  $d A y $.
  $d A z $.
  $d ph x $.
  $d ph y $.
  $d x y $.
  rmfull070.1 $e |- A e. _V $.
  rmfull070.2 $e |- ( ph -> A. y e. A E. z e. A ps ) $.
  $( Shared derivation using fmpod, a1i, eqid, eldifsnd, a1i. $)
  rmfull070 $p |- ( ph -> ( x e. NN , y e. A |-> { z e. A | ps } ) : ( NN X. A
    ) --> ( ~P A \ { (/) } ) ) $=
    wph vx vy cn cA wps vz cA crab cA cpw c0 csn cdif vx vy cn cA wps vz cA
      crab cmpo vx vy cn cA wps vz cA crab cmpo vx vy cn cA wps vz cA crab
      cmpo wceq wph vx vy cn cA wps vz cA crab cmpo eqid a1i wph vx cv cn wcel
      vy cv cA wcel wa wa wps vz cA crab cA cpw c0 wps vz cA crab cA cpw wcel
      wph vx cv cn wcel vy cv cA wcel wa wa wps vz cA crab cA wss wps vz cA
      crab cA cpw wcel wps vz cA ssrab2 wps vz cA crab cA cpw wcel wps vz cA
      crab cA wss wps vz cA crab cA wps vz cA rmfull070.1 rabex elpw biimpri
      ax-mp a1i wph vx cv cn wcel vy cv cA wcel wa wa wps vz cA wrex wps vz cA
      crab c0 wne wph vx cv cn wcel vy cv cA wcel wa wa wph vy cv cA wcel wa
      wps vz cA wrex wph vx cv cn wcel vy cv cA wcel wa wa wph vy cv cA wcel
      wph vx cv cn wcel vy cv cA wcel wa simpl wph vx cv cn wcel vy cv cA wcel
      wa wa vx cv cn wcel vy cv cA wcel wph vx cv cn wcel vy cv cA wcel wa
      simpr simprd jca wph wps vz cA wrex vy cA rmfull070.2 r19.21bi syl wps
      vz cA rabn0 sylibr eldifsnd fmpod $.
$}
${
  $d i t u $.
  $d i ph $.
  $d i W $.
  $d t ph $.
  $d t W $.
  $d u ph $.
  $d u W $.
  rmgoursmove.1 $e |- ( ph -> A. t e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) E. u
    e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ( ( 2nd ` u ) = ( ( 2nd ` t ) / 2 )
    /\ ( ( 1st ` ( 1st ` t ) ) <_ ( 1st ` ( 1st ` u ) ) /\ ( ( 1st ` ( 1st ` u
    ) ) + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) /\ ( (
    2nd ` ( 1st ` t ) ) <_ ( 2nd ` ( 1st ` u ) ) /\ ( ( 2nd ` ( 1st ` u ) ) +
    ( 2nd ` u ) ) <_ ( ( 2nd ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) ) ) $.
  $( Form the nonempty transition sets for dependent choice. $)
  rmgoursmove $p |- ( ph -> ( i e. NN , t e. ( ( ( RR X. RR ) X. RR+ ) i^i W )
    |-> { u e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) | ( ( 2nd ` u ) = ( ( 2nd ` t
    ) / 2 ) /\ ( ( 1st ` ( 1st ` t ) ) <_ ( 1st ` ( 1st ` u ) ) /\ ( ( 1st ` (
    1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` t ) ) + ( 2nd ` t ) ) )
    /\ ( ( 2nd ` ( 1st ` t ) ) <_ ( 2nd ` ( 1st ` u ) ) /\ ( ( 2nd ` ( 1st ` u
    ) ) + ( 2nd ` u ) ) <_ ( ( 2nd ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) ) } ) : (
    NN X. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ) --> ( ~P ( ( ( RR X. RR ) X. RR+
    ) i^i W ) \ { (/) } ) ) $=
    wph vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv
      vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv
      caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt
      cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd
      cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc
      co cle wbr wa w3a vi vt vu cr cr cxp crp cxp cW cin cr cr cxp crp cxp cW
      cr cr cxp crp cr cr reex reex xpex rpex xpex inex1 rmgoursmove.1
      rmfull070 $.
$}

${
  $d i t u $.
  $d i W $.
  $d i T $.
  $d i P $.
  $d i M $.
  $d t W $.
  $d t T $.
  $d t P $.
  $d t M $.
  $d u W $.
  $d u T $.
  $d u P $.
  $d u M $.
  rmgourschoice.1 $e |- ( ph -> M e. NN ) $.
  rmgourschoice.2 $e |- ( ph -> T e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ) $.
  $( Unpack a step of the recursive choice as inclusion and exact halving of
    the side. $)
  rmgourschoice $p |- ( ph -> ( P e. ( M ( i e. NN , t e. ( ( ( RR X. RR ) X.
    RR+ ) i^i W ) |-> { u e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) | ( ( 2nd ` u )
    = ( ( 2nd ` t ) / 2 ) /\ ( ( 1st ` ( 1st ` t ) ) <_ ( 1st ` ( 1st ` u ) )
    /\ ( ( 1st ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` t ) ) + (
    2nd ` t ) ) ) /\ ( ( 2nd ` ( 1st ` t ) ) <_ ( 2nd ` ( 1st ` u ) ) /\ ( (
    2nd ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 2nd ` ( 1st ` t ) ) + ( 2nd ` t
    ) ) ) ) } ) T ) <-> ( P e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) /\ ( ( 2nd `
    P ) = ( ( 2nd ` T ) / 2 ) /\ ( ( 1st ` ( 1st ` T ) ) <_ ( 1st ` ( 1st ` P
    ) ) /\ ( ( 1st ` ( 1st ` P ) ) + ( 2nd ` P ) ) <_ ( ( 1st ` ( 1st ` T ) )
    + ( 2nd ` T ) ) ) /\ ( ( 2nd ` ( 1st ` T ) ) <_ ( 2nd ` ( 1st ` P ) ) /\ (
    ( 2nd ` ( 1st ` P ) ) + ( 2nd ` P ) ) <_ ( ( 2nd ` ( 1st ` T ) ) + ( 2nd `
    T ) ) ) ) ) ) ) $=
    wph cP cM cT vi vt cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd
      cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle
      wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st
      cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv
      c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc
      co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr
      cr cxp crp cxp cW cin crab cmpo co wcel cP vu cv c2nd cfv cT c2nd cfv c2
      cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv
      c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd
      cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle
      wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab
      wcel cP cr cr cxp crp cxp cW cin wcel cP c2nd cfv cT c2nd cfv c2 cdiv co
      wceq cT c1st cfv c1st cfv cP c1st cfv c1st cfv cle wbr cP c1st cfv c1st
      cfv cP c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle
      wbr wa cT c1st cfv c2nd cfv cP c1st cfv c2nd cfv cle wbr cP c1st cfv
      c2nd cfv cP c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co
      cle wbr wa w3a wa wph cM cT vi vt cn cr cr cxp crp cxp cW cin vu cv c2nd
      cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st
      cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt
      cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv
      c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv
      c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle
      wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo co vu cv c2nd cfv cT
      c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv
      cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st
      cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv
      c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st
      cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW
      cin crab cP wph cM cn wcel cT cr cr cxp crp cxp cW cin wcel cM cT vi vt
      cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co
      wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st
      cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd
      cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv
      cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv
      c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW
      cin crab cmpo co vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv
      c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv
      c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa
      cT c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd
      cfv vu cv c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co
      cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab wceq rmgourschoice.1
      rmgourschoice.2 vi vt cM cT cn cr cr cxp crp cxp cW cin vu cv c2nd cfv
      vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv
      c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv
      c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd
      cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd
      cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa
      w3a vu cr cr cxp crp cxp cW cin crab vu cv c2nd cfv cT c2nd cfv c2 cdiv
      co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st
      cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv
      caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr
      vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv c2nd cfv cT
      c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab vi vt
      cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co
      wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st
      cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd
      cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv
      cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv
      c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW
      cin crab cmpo vi cv cM wceq vt cv cT wceq wa vu cv c2nd cfv vt cv c2nd
      cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle
      wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st
      cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv
      c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc
      co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cv
      c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv
      c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st
      cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv
      c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc
      co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp
      crp cxp cW cin vi cv cM wceq vt cv cT wceq wa vu cv c2nd cfv vt cv c2nd
      cfv c2 cdiv co wceq vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq vt cv
      c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st
      cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc
      co cle wbr wa cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv
      c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd
      cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv
      cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv
      c2nd cfv vt cv c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv
      c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc
      co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa vi cv cM wceq vt
      cv cT wceq wa vu cv c2nd cfv vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co cT
      c2nd cfv c2 cdiv co vu cv c2nd cfv vu cv c2nd cfv wceq vi cv cM wceq vt
      cv cT wceq wa vu cv c2nd cfv eqid a1i vi cv cM wceq vt cv cT wceq wa vt
      cv c2nd cfv cT c2nd cfv c2 cdiv vi cv cM wceq vt cv cT wceq wa vt cv cT
      c2nd vi cv cM wceq vt cv cT wceq simpr fveq2d oveq1d eqeq12d vi cv cM
      wceq vt cv cT wceq wa vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv
      cle wbr cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st
      cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd
      cfv caddc co cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT
      c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr vi cv cM wceq vt cv cT
      wceq wa vt cv c1st cfv c1st cT c1st cfv vu cv c1st cfv c1st cfv vu cv
      c1st cfv c1st cfv cle vi cv cM wceq vt cv cT wceq wa vt cv cT c1st vi cv
      cM wceq vt cv cT wceq simpr fveq2d vu cv c1st cfv c1st cfv vu cv c1st
      cfv c1st cfv wceq vi cv cM wceq vt cv cT wceq wa vu cv c1st cfv c1st cfv
      eqid a1i rmrg379 vi cv cM wceq vt cv cT wceq wa vu cv c1st cfv c1st cfv
      vu cv c2nd cfv caddc co vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co
      vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cT c1st cfv c1st cfv cT
      c2nd cfv caddc co cle vi cv cM wceq vt cv cT wceq wa vu cv c1st cfv c1st
      cfv vu cv c2nd cfv rmctrl044 vi cv cM wceq vt cv cT wceq wa vt cv c1st
      cfv c1st cfv cT c1st cfv c1st cfv vt cv c2nd cfv cT c2nd cfv caddc vi cv
      cM wceq vt cv cT wceq wa vt cv c1st cfv cT c1st cfv c1st vi cv cM wceq
      vt cv cT wceq wa vt cv cT c1st vi cv cM wceq vt cv cT wceq simpr fveq2d
      fveq2d vi cv cM wceq vt cv cT wceq wa vt cv cT c2nd vi cv cM wceq vt cv
      cT wceq simpr fveq2d oveq12d breq12d anbi12d vi cv cM wceq vt cv cT wceq
      wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr cT c1st cfv
      c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv
      c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle
      wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv caddc co cle wbr vi cv cM wceq vt cv cT wceq wa vt cv c1st
      cfv c2nd cT c1st cfv vu cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle
      vi cv cM wceq vt cv cT wceq wa vt cv cT c1st vi cv cM wceq vt cv cT wceq
      simpr fveq2d vu cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv wceq vi cv
      cM wceq vt cv cT wceq wa vu cv c1st cfv c2nd cfv eqid a1i rmrg379 vi cv
      cM wceq vt cv cT wceq wa vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co
      vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv
      vt cv c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle vi
      cv cM wceq vt cv cT wceq wa vu cv c1st cfv c2nd cfv vu cv c2nd cfv
      rmctrl044 vi cv cM wceq vt cv cT wceq wa vt cv c1st cfv c2nd cfv cT c1st
      cfv c2nd cfv vt cv c2nd cfv cT c2nd cfv caddc vi cv cM wceq vt cv cT
      wceq wa vt cv c1st cfv cT c1st cfv c2nd vi cv cM wceq vt cv cT wceq wa
      vt cv cT c1st vi cv cM wceq vt cv cT wceq simpr fveq2d fveq2d vi cv cM
      wceq vt cv cT wceq wa vt cv cT c2nd vi cv cM wceq vt cv cT wceq simpr
      fveq2d oveq12d breq12d anbi12d 3anbi123d rabbidv vi vt cn cr cr cxp crp
      cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv
      c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv
      c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle
      wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv
      c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv
      c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo
      eqid vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu
      cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv
      caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st
      cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu
      cv c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr
      wa w3a vu cr cr cxp crp cxp cW cin cr cr cxp crp cxp cW cr cr cxp crp cr
      cr reex reex xpex rpex xpex inex1 rabex ovmpoa syl2anc eleq2d vu cv c2nd
      cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st
      cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv
      c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st
      cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a cP c2nd cfv cT
      c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv cP c1st cfv c1st cfv cle
      wbr cP c1st cfv c1st cfv cP c2nd cfv caddc co cT c1st cfv c1st cfv cT
      c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv cP c1st cfv c2nd cfv
      cle wbr cP c1st cfv c2nd cfv cP c2nd cfv caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv caddc co cle wbr wa w3a vu cP cr cr cxp crp cxp cW cin vu cP
      vu cv cT cP cT vu cv cP wceq id cT c2nd cfv cT c2nd cfv wceq vu cv cP
      wceq cT c2nd cfv eqid a1i cT c1st cfv c1st cfv cT c1st cfv c1st cfv wceq
      vu cv cP wceq cT c1st cfv c1st cfv eqid a1i vu cv cP wceq vu cv c1st cfv
      cP c1st cfv c1st vu cP c1st rmfsx038 fveq2d vu cv cP wceq vu cv c1st cfv
      c1st cfv cP c1st cfv c1st cfv vu cv c2nd cfv cP c2nd cfv caddc vu cv cP
      wceq vu cv c1st cfv cP c1st cfv c1st vu cP c1st rmfsx038 fveq2d vu cP
      c2nd rmfsx038 oveq12d vu cv cP wceq cT c1st cfv c1st cfv cT c2nd cfv
      rmctrl044 cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq vu cv cP wceq
      cT c1st cfv c2nd cfv eqid a1i vu cv cP wceq vu cv c1st cfv cP c1st cfv
      c2nd vu cP c1st rmfsx038 fveq2d vu cv cP wceq vu cv c1st cfv c2nd cfv cP
      c1st cfv c2nd cfv vu cv c2nd cfv cP c2nd cfv caddc vu cv cP wceq vu cv
      c1st cfv cP c1st cfv c2nd vu cP c1st rmfsx038 fveq2d vu cP c2nd rmfsx038
      oveq12d vu cv cP wceq cT c1st cfv c2nd cfv cT c2nd cfv rmctrl044 rmcs230
      elrab bitrdi $.
$}
${
  $d ps x $.
  rmfull069.1 $e |- ( ph -> ps ) $.
  rmfull069.2 $e |- ( ph -> A. x e. NN th ) $.
  rmfull069.3 $e |- ( ( ps /\ x e. NN ) -> ( th <-> ( ta /\ ch ) ) ) $.
  $( Shared derivation using jca, mpd, syl, ralimdva, ex. $)
  rmfull069 $p |- ( ph -> ( ps /\ A. x e. NN ch ) ) $=
    wph wps wch vx cn wral rmfull069.1 wph wth vx cn wral wch vx cn wral
      rmfull069.2 wph wps wth vx cn wral wch vx cn wral wi rmfull069.1 wps wth
      wch vx cn wps vx cv cn wcel wa wth wch wps vx cv cn wcel wa wth wa wta
      wch wth wps vx cv cn wcel wa wth simpr wps vx cv cn wcel wa wth wta wch
      wa wb wth rmfull069.3 adantr rmws363 ex ralimdva syl mpd jca $.
$}


${
  $d n i t u $.
  $d n F $.
  $d n W $.
  $d i F $.
  $d i W $.
  $d t F $.
  $d t W $.
  $d u F $.
  $d u W $.
  rmgoursrun.1 $e |- ( ph -> F : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W ) ) $.
  rmgoursrun.2 $e |- ( ph -> A. n e. NN ( F ` ( n + 1 ) ) e. ( n ( i e. NN , t
    e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) |-> { u e. ( ( ( RR X. RR ) X. RR+ )
    i^i W ) | ( ( 2nd ` u ) = ( ( 2nd ` t ) / 2 ) /\ ( ( 1st ` ( 1st ` t ) )
    <_ ( 1st ` ( 1st ` u ) ) /\ ( ( 1st ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( (
    1st ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) /\ ( ( 2nd ` ( 1st ` t ) ) <_ ( 2nd
    ` ( 1st ` u ) ) /\ ( ( 2nd ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 2nd ` (
    1st ` t ) ) + ( 2nd ` t ) ) ) ) } ) ( F ` n ) ) ) $.
  $( Every successive square in the chosen sequence is nested and has half the
    side. $)
  rmgoursrun $p |- ( ph -> ( F : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W ) /\
    A. n e. NN ( ( 2nd ` ( F ` ( n + 1 ) ) ) = ( ( 2nd ` ( F ` n ) ) / 2 ) /\
    ( ( 1st ` ( 1st ` ( F ` n ) ) ) <_ ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) ) )
    /\ ( ( 1st ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) ) )
    <_ ( ( 1st ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) /\ ( ( 2nd `
    ( 1st ` ( F ` n ) ) ) <_ ( 2nd ` ( 1st ` ( F ` ( n + 1 ) ) ) ) /\ ( ( 2nd
    ` ( 1st ` ( F ` ( n + 1 ) ) ) ) + ( 2nd ` ( F ` ( n + 1 ) ) ) ) <_ ( ( 2nd
    ` ( 1st ` ( F ` n ) ) ) + ( 2nd ` ( F ` n ) ) ) ) ) ) ) $=
    wph cn cr cr cxp crp cxp cW cin cF wf vn cv c1 caddc co cF cfv c2nd cfv vn
      cv cF cfv c2nd cfv c2 cdiv co wceq vn cv cF cfv c1st cfv c1st cfv vn cv
      c1 caddc co cF cfv c1st cfv c1st cfv cle wbr vn cv c1 caddc co cF cfv
      c1st cfv c1st cfv vn cv c1 caddc co cF cfv c2nd cfv caddc co vn cv cF
      cfv c1st cfv c1st cfv vn cv cF cfv c2nd cfv caddc co cle wbr wa vn cv cF
      cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co cF cfv c1st cfv c2nd cfv vn cv c1 caddc co cF cfv c2nd
      cfv caddc co vn cv cF cfv c1st cfv c2nd cfv vn cv cF cfv c2nd cfv caddc
      co cle wbr wa w3a vn cv c1 caddc co cF cfv vn cv vn cv cF cfv vi vt cn
      cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq
      vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv
      c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv
      caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle
      wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd
      cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin
      crab cmpo co wcel vn cv c1 caddc co cF cfv cr cr cxp crp cxp cW cin wcel
      vn rmgoursrun.1 rmgoursrun.2 cn cr cr cxp crp cxp cW cin cF wf vn cv cn
      wcel wa vu vt vn cv c1 caddc co cF cfv vn cv cF cfv vi vn cv cW cn cr cr
      cxp crp cxp cW cin cF wf vn cv cn wcel simpr cn cr cr cxp crp cxp cW cin
      cF wf vn cv cn wcel wa cn cr cr cxp crp cxp cW cin vn cv cF cn cr cr cxp
      crp cxp cW cin cF wf vn cv cn wcel simpl cn cr cr cxp crp cxp cW cin cF
      wf vn cv cn wcel simpr ffvelcdmd rmgourschoice rmfull069 $.
$}

${
  $d n i t u f g $.
  $d n W $.
  $d n ph $.
  $d i W $.
  $d i ph $.
  $d t W $.
  $d t ph $.
  $d u W $.
  $d u ph $.
  $d f W $.
  $d f ph $.
  $d g W $.
  $d g ph $.
  rmgoursdc.1 $e |- ( ph -> ( ( ( RR X. RR ) X. RR+ ) i^i W ) =/= (/) ) $.
  rmgoursdc.2 $e |- ( ph -> A. t e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) E. u e.
    ( ( ( RR X. RR ) X. RR+ ) i^i W ) ( ( 2nd ` u ) = ( ( 2nd ` t ) / 2 ) /\ (
    ( 1st ` ( 1st ` t ) ) <_ ( 1st ` ( 1st ` u ) ) /\ ( ( 1st ` ( 1st ` u ) )
    + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) /\ ( ( 2nd `
    ( 1st ` t ) ) <_ ( 2nd ` ( 1st ` u ) ) /\ ( ( 2nd ` ( 1st ` u ) ) + ( 2nd
    ` u ) ) <_ ( ( 2nd ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) ) ) $.
  $( Starting at one bad square, dependent choice gives an infinite nested
    sequence of bad squares. $)
  rmgoursdc $p |- ( ph -> E. f ( f : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W )
    /\ A. n e. NN ( ( 2nd ` ( f ` ( n + 1 ) ) ) = ( ( 2nd ` ( f ` n ) ) / 2 )
    /\ ( ( 1st ` ( 1st ` ( f ` n ) ) ) <_ ( 1st ` ( 1st ` ( f ` ( n + 1 ) ) )
    ) /\ ( ( 1st ` ( 1st ` ( f ` ( n + 1 ) ) ) ) + ( 2nd ` ( f ` ( n + 1 ) ) )
    ) <_ ( ( 1st ` ( 1st ` ( f ` n ) ) ) + ( 2nd ` ( f ` n ) ) ) ) /\ ( ( 2nd
    ` ( 1st ` ( f ` n ) ) ) <_ ( 2nd ` ( 1st ` ( f ` ( n + 1 ) ) ) ) /\ ( (
    2nd ` ( 1st ` ( f ` ( n + 1 ) ) ) ) + ( 2nd ` ( f ` ( n + 1 ) ) ) ) <_ ( (
    2nd ` ( 1st ` ( f ` n ) ) ) + ( 2nd ` ( f ` n ) ) ) ) ) ) ) $=
    wph vg cv cr cr cxp crp cxp cW cin wcel cn cr cr cxp crp cxp cW cin vf cv
      wf vn cv c1 caddc co vf cv cfv c2nd cfv vn cv vf cv cfv c2nd cfv c2 cdiv
      co wceq vn cv vf cv cfv c1st cfv c1st cfv vn cv c1 caddc co vf cv cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co vf cv cfv c1st cfv c1st cfv
      vn cv c1 caddc co vf cv cfv c2nd cfv caddc co vn cv vf cv cfv c1st cfv
      c1st cfv vn cv vf cv cfv c2nd cfv caddc co cle wbr wa vn cv vf cv cfv
      c1st cfv c2nd cfv vn cv c1 caddc co vf cv cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co vf cv cfv c1st cfv c2nd cfv vn cv c1 caddc co vf cv
      cfv c2nd cfv caddc co vn cv vf cv cfv c1st cfv c2nd cfv vn cv vf cv cfv
      c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vf wex vg wph cr cr cxp
      crp cxp cW cin c0 wne vg cv cr cr cxp crp cxp cW cin wcel vg wex
      rmgoursdc.1 vg cr cr cxp crp cxp cW cin n0 sylib wph vg cv cr cr cxp crp
      cxp cW cin wcel wa cn cr cr cxp crp cxp cW cin vf cv wf c1 vf cv cfv vg
      cv wceq vn cv c1 caddc co vf cv cfv vn cv vn cv vf cv cfv vi vt cn cr cr
      cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv
      c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st
      cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc
      co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu
      cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt
      cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab
      cmpo co wcel vn cn wral w3a vf wex cn cr cr cxp crp cxp cW cin vf cv wf
      vn cv c1 caddc co vf cv cfv c2nd cfv vn cv vf cv cfv c2nd cfv c2 cdiv co
      wceq vn cv vf cv cfv c1st cfv c1st cfv vn cv c1 caddc co vf cv cfv c1st
      cfv c1st cfv cle wbr vn cv c1 caddc co vf cv cfv c1st cfv c1st cfv vn cv
      c1 caddc co vf cv cfv c2nd cfv caddc co vn cv vf cv cfv c1st cfv c1st
      cfv vn cv vf cv cfv c2nd cfv caddc co cle wbr wa vn cv vf cv cfv c1st
      cfv c2nd cfv vn cv c1 caddc co vf cv cfv c1st cfv c2nd cfv cle wbr vn cv
      c1 caddc co vf cv cfv c1st cfv c2nd cfv vn cv c1 caddc co vf cv cfv c2nd
      cfv caddc co vn cv vf cv cfv c1st cfv c2nd cfv vn cv vf cv cfv c2nd cfv
      caddc co cle wbr wa w3a vn cn wral wa vf wex wph vg cv cr cr cxp crp cxp
      cW cin wcel wa cr cr cxp crp cxp cW cin cvv wcel vg cv cr cr cxp crp cxp
      cW cin wcel cn cr cr cxp crp cxp cW cin cxp cr cr cxp crp cxp cW cin cpw
      c0 csn cdif vi vt cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd
      cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle
      wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st
      cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv
      c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc
      co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr
      cr cxp crp cxp cW cin crab cmpo wf cn cr cr cxp crp cxp cW cin vf cv wf
      c1 vf cv cfv vg cv wceq vn cv c1 caddc co vf cv cfv vn cv vn cv vf cv
      cfv vi vt cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2
      cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu
      cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt
      cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv
      c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv
      c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp
      crp cxp cW cin crab cmpo co wcel vn cn wral w3a vf wex cr cr cxp crp cxp
      cW cin cvv wcel wph vg cv cr cr cxp crp cxp cW cin wcel wa cr cr cxp crp
      cxp cW cr cr cxp crp cr cr reex reex xpex rpex xpex inex1 a1i wph vg cv
      cr cr cxp crp cxp cW cin wcel simpr wph cn cr cr cxp crp cxp cW cin cxp
      cr cr cxp crp cxp cW cin cpw c0 csn cdif vi vt cn cr cr cxp crp cxp cW
      cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st
      cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd
      cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa
      vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv
      c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv
      caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo wf vg cv
      cr cr cxp crp cxp cW cin wcel wph vu vt vi cW rmgoursdc.2 rmgoursmove
      adantr cr cr cxp crp cxp cW cin vg cv vf vn vi vt cn cr cr cxp crp cxp
      cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st
      cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd
      cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa
      vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv
      c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv
      caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo c1 cvv cn
      1z nnuz axdc4uz syl3anc cn cr cr cxp crp cxp cW cin vf cv wf c1 vf cv
      cfv vg cv wceq vn cv c1 caddc co vf cv cfv vn cv vn cv vf cv cfv vi vt
      cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co
      wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st
      cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd
      cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv
      cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv
      c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW
      cin crab cmpo co wcel vn cn wral w3a cn cr cr cxp crp cxp cW cin vf cv
      wf vn cv c1 caddc co vf cv cfv c2nd cfv vn cv vf cv cfv c2nd cfv c2 cdiv
      co wceq vn cv vf cv cfv c1st cfv c1st cfv vn cv c1 caddc co vf cv cfv
      c1st cfv c1st cfv cle wbr vn cv c1 caddc co vf cv cfv c1st cfv c1st cfv
      vn cv c1 caddc co vf cv cfv c2nd cfv caddc co vn cv vf cv cfv c1st cfv
      c1st cfv vn cv vf cv cfv c2nd cfv caddc co cle wbr wa vn cv vf cv cfv
      c1st cfv c2nd cfv vn cv c1 caddc co vf cv cfv c1st cfv c2nd cfv cle wbr
      vn cv c1 caddc co vf cv cfv c1st cfv c2nd cfv vn cv c1 caddc co vf cv
      cfv c2nd cfv caddc co vn cv vf cv cfv c1st cfv c2nd cfv vn cv vf cv cfv
      c2nd cfv caddc co cle wbr wa w3a vn cn wral wa vf cn cr cr cxp crp cxp
      cW cin vf cv wf c1 vf cv cfv vg cv wceq vn cv c1 caddc co vf cv cfv vn
      cv vn cv vf cv cfv vi vt cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt
      cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st
      cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st
      cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv
      vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv
      caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a
      vu cr cr cxp crp cxp cW cin crab cmpo co wcel vn cn wral w3a vu vt vi vn
      vf cv cW cn cr cr cxp crp cxp cW cin vf cv wf c1 vf cv cfv vg cv wceq vn
      cv c1 caddc co vf cv cfv vn cv vn cv vf cv cfv vi vt cn cr cr cxp crp
      cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv
      c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv
      c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle
      wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv
      c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv
      c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo
      co wcel vn cn wral w3a cn cr cr cxp crp cxp cW cin vf cv wf c1 vf cv cfv
      vg cv wceq vn cv c1 caddc co vf cv cfv vn cv vn cv vf cv cfv vi vt cn cr
      cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt
      cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st
      cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc
      co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu
      cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt
      cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin crab
      cmpo co wcel vn cn wral cn cr cr cxp crp cxp cW cin vf cv wf c1 vf cv
      cfv vg cv wceq vn cv c1 caddc co vf cv cfv vn cv vn cv vf cv cfv vi vt
      cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co
      wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st
      cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv c1st cfv vt cv c2nd
      cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv
      cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co vt cv c1st cfv
      c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW
      cin crab cmpo co wcel vn cn wral w3a id simp1d cn cr cr cxp crp cxp cW
      cin vf cv wf c1 vf cv cfv vg cv wceq vn cv c1 caddc co vf cv cfv vn cv
      vn cv vf cv cfv vi vt cn cr cr cxp crp cxp cW cin vu cv c2nd cfv vt cv
      c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv c1st cfv c1st cfv
      cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co vt cv c1st cfv
      c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st cfv c2nd cfv vu
      cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv
      caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle wbr wa w3a
      vu cr cr cxp crp cxp cW cin crab cmpo co wcel vn cn wral w3a cn cr cr
      cxp crp cxp cW cin vf cv wf c1 vf cv cfv vg cv wceq vn cv c1 caddc co vf
      cv cfv vn cv vn cv vf cv cfv vi vt cn cr cr cxp crp cxp cW cin vu cv
      c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv
      c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc
      co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st
      cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu
      cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle
      wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo co wcel vn cn wral cn
      cr cr cxp crp cxp cW cin vf cv wf c1 vf cv cfv vg cv wceq vn cv c1 caddc
      co vf cv cfv vn cv vn cv vf cv cfv vi vt cn cr cr cxp crp cxp cW cin vu
      cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv vu cv
      c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc
      co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt cv c1st
      cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu
      cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc co cle
      wbr wa w3a vu cr cr cxp crp cxp cW cin crab cmpo co wcel vn cn wral w3a
      id simp3d rmgoursrun eximi syl exlimddv $.
$}

${
  $d n i t u f x y r $.
  $d n W $.
  $d n ph $.
  $d i W $.
  $d i ph $.
  $d t W $.
  $d t ph $.
  $d u W $.
  $d u ph $.
  $d f W $.
  $d f ph $.
  $d x W $.
  $d x ph $.
  $d y W $.
  $d y ph $.
  $d r W $.
  $d r ph $.
  rmgourschain.1 $e |- ( ph -> E. x e. RR E. y e. RR E. r e. RR+ <. x , y , r
    >. e. W ) $.
  rmgourschain.2 $e |- ( ( ph /\ ( x e. RR /\ y e. RR /\ r e. RR+ ) ) -> ( <.
    x , y , r >. e. W -> ( ( <. x , y , ( r / 2 ) >. e. W \/ <. ( x + ( r / 2
    ) ) , y , ( r / 2 ) >. e. W ) \/ ( <. x , ( y + ( r / 2 ) ) , ( r / 2 ) >.
    e. W \/ <. ( x + ( r / 2 ) ) , ( y + ( r / 2 ) ) , ( r / 2 ) >. e. W ) ) )
    ) $.
  $( The four-square alternative can be iterated while preserving all the
    original constraints in the bad predicate. $)
  rmgourschain $p |- ( ph -> E. f ( f : NN --> ( ( ( RR X. RR ) X. RR+ ) i^i W
    ) /\ A. n e. NN ( ( 2nd ` ( f ` ( n + 1 ) ) ) = ( ( 2nd ` ( f ` n ) ) / 2
    ) /\ ( ( 1st ` ( 1st ` ( f ` n ) ) ) <_ ( 1st ` ( 1st ` ( f ` ( n + 1 ) )
    ) ) /\ ( ( 1st ` ( 1st ` ( f ` ( n + 1 ) ) ) ) + ( 2nd ` ( f ` ( n + 1 ) )
    ) ) <_ ( ( 1st ` ( 1st ` ( f ` n ) ) ) + ( 2nd ` ( f ` n ) ) ) ) /\ ( (
    2nd ` ( 1st ` ( f ` n ) ) ) <_ ( 2nd ` ( 1st ` ( f ` ( n + 1 ) ) ) ) /\ (
    ( 2nd ` ( 1st ` ( f ` ( n + 1 ) ) ) ) + ( 2nd ` ( f ` ( n + 1 ) ) ) ) <_ (
    ( 2nd ` ( 1st ` ( f ` n ) ) ) + ( 2nd ` ( f ` n ) ) ) ) ) ) ) $=
    wph vu vt vf vn cW wph vx vy cW vr rmgourschain.1 rmgoursstart wph vx vy
      vu vt cW vr rmgourschain.2 rmgourschildren rmgoursdc $.
$}
