${
  rmrtslit.d $e |- D = ( CC \ ( -oo (,] 0 ) ) $.
  $( The logarithm domain contains one. $)
  rmrtslit1 $p |- 1 e. D $=
    c1 cD wcel c1 cc wcel c1 cr wcel c1 crp wcel wi wa c1 cc wcel c1 cr wcel
      c1 crp wcel wi ax-1cn c1 crp wcel c1 cr wcel 1rp a1i pm3.2i c1 cD
      rmrtslit.d ellogdm mpbir $.
  $( The logarithm domain omits zero. $)
  rmrtslit0 $p |- -. 0 e. D $=
    cc0 cD wcel cc0 cc0 wne cc0 neirr cc0 cD rmrtslit.d logdmn0 mto $.
$}

${
  $d A y $.
  $d X y $.
  rmrtquot.m $e |- M = ( y e. CC |-> ( y / A ) ) $.
  rmrtquot.a $e |- ( ph -> A e. CC ) $.
  rmrtquot.n $e |- ( ph -> A =/= 0 ) $.
  rmrtquot.x $e |- ( ph -> X e. CC ) $.
  $( Value of the change of coordinates sending the specified nonzero point to
    one. $)
  rmrtquot $p |- ( ph -> ( M ` X ) = ( X / A ) ) $=
    wph cX cc wcel cX cA cdiv co cc wcel cX cM cfv cX cA cdiv co wceq
      rmrtquot.x wph cX cA rmrtquot.x rmrtquot.a rmrtquot.n divcld vy cX vy cv
      cA cdiv co cX cA cdiv co cc cc cM vy cv cX cA cdiv oveq1 rmrtquot.m
      fvmptg syl2anc $.
$}

${
  $d A y $.
  rmrtsect.d $e |- D = ( CC \ ( -oo (,] 0 ) ) $.
  rmrtsect.m $e |- M = ( y e. CC |-> ( y / A ) ) $.
  rmrtsect.u $e |- U = ( `' M " D ) $.
  rmrtsect.a $e |- ( ph -> A e. CC ) $.
  rmrtsect.n $e |- ( ph -> A =/= 0 ) $.
  $( Division by a nonzero scalar is continuous. $)
  rmrtsectm $p |- ( ph -> M e. ( CC -cn-> CC ) ) $=
    wph cA cc wcel cA cc0 wne cM cc cc ccncf co wcel rmrtsect.a rmrtsect.n vy
      cA cM rmrtsect.m divccncf syl2anc $.
  $( Function type of the coordinate change. $)
  rmrtsectf $p |- ( ph -> M : CC --> CC ) $=
    wph cM cc cc ccncf co wcel cc cc cM wf wph vy cA cD cU cM rmrtsect.d
      rmrtsect.m rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectm cc cc cM cncff syl
      $.
  $( The preimage of the slit plane is open. $)
  rmrtsectop $p |- ( ph -> U e. ( TopOpen ` CCfld ) ) $=
    wph cU cM ccnv cD cima ccnfld ctopn cfv rmrtsect.u wph cM ccnfld ctopn cfv
      ccnfld ctopn cfv ccn co wcel cD ccnfld ctopn cfv wcel cM ccnv cD cima
      ccnfld ctopn cfv wcel wph cM cc cc ccncf co ccnfld ctopn cfv ccnfld
      ctopn cfv ccn co wph vy cA cD cU cM rmrtsect.d rmrtsect.m rmrtsect.u
      rmrtsect.a rmrtsect.n rmrtsectm ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cncfcn1 eleqtrdi cD ccnfld ctopn cfv wcel wph cD rmrtsect.d logdmopn a1i
      cD cM ccnfld ctopn cfv ccnfld ctopn cfv cnima syl2anc eqeltrid $.
  $( The open neighbourhood lies in the complex plane. $)
  rmrtsectss $p |- ( ph -> U C_ CC ) $=
    wph cU ccnfld ctopn cfv cuni cc wph cU ccnfld ctopn cfv wcel cU ccnfld
      ctopn cfv cuni wss wph vy cA cD cU cM rmrtsect.d rmrtsect.m rmrtsect.u
      rmrtsect.a rmrtsect.n rmrtsectop cU ccnfld ctopn cfv elssuni syl
      unicntop sseqtrrdi $.
  $( The specified nonzero point belongs to the neighbourhood. $)
  rmrtsectbase $p |- ( ph -> A e. U ) $=
    wph cA cU wcel cA cc wcel cA cM cfv cD wcel wa wph cA cc wcel cA cM cfv cD
      wcel rmrtsect.a wph cA cM cfv c1 cD wph cA cM cfv cA cA cdiv co c1 wph
      vy cA cM cA rmrtsect.m rmrtsect.a rmrtsect.n rmrtsect.a rmrtquot wph cA
      rmrtsect.a rmrtsect.n dividd eqtrd cD rmrtsect.d rmrtslit1 eqeltrdi jca
      wph cA cU wcel cA cM ccnv cD cima wcel cA cc wcel cA cM cfv cD wcel wa
      cA cU wcel cA cM ccnv cD cima wcel wb wph cU cM ccnv cD cima cA
      rmrtsect.u eleq2i a1i wph cM cc wfn cA cM ccnv cD cima wcel cA cc wcel
      cA cM cfv cD wcel wa wb wph cc cc cM wph vy cA cD cU cM rmrtsect.d
      rmrtsect.m rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectf ffnd cc cA cD cM
      elpreima syl bitrd mpbird $.
  $( Zero does not belong to the neighbourhood. $)
  rmrtsectnz $p |- ( ph -> -. 0 e. U ) $=
    wph cc0 cU wcel cc0 cc wcel cc0 cM cfv cD wcel wa wph cc0 cM cfv cD wcel
      cc0 cc wcel cc0 cM cfv cD wcel wa wph cc0 cM cfv cD wcel cc0 cD wcel cc0
      cD wcel wn wph cD rmrtsect.d rmrtslit0 a1i wph cc0 cM cfv cc0 cD wph cc0
      cM cfv cc0 cA cdiv co cc0 wph vy cA cM cc0 rmrtsect.m rmrtsect.a
      rmrtsect.n wph 0cnd rmrtquot wph cA rmrtsect.a rmrtsect.n div0d eqtrd
      eleq1d mtbird cc0 cc wcel cc0 cM cfv cD wcel simpr nsyl wph cc0 cU wcel
      cc0 cM ccnv cD cima wcel cc0 cc wcel cc0 cM cfv cD wcel wa cc0 cU wcel
      cc0 cM ccnv cD cima wcel wb wph cU cM ccnv cD cima cc0 rmrtsect.u eleq2i
      a1i wph cM cc wfn cc0 cM ccnv cD cima wcel cc0 cc wcel cc0 cM cfv cD
      wcel wa wb wph cc cc cM wph vy cA cD cU cM rmrtsect.d rmrtsect.m
      rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectf ffnd cc cc0 cD cM elpreima
      syl bitrd mtbird $.
  $( The restricted coordinate map takes values in the slit plane. $)
  rmrtsectresf $p |- ( ph -> ( M |` U ) : U --> D ) $=
    wph cc cc cU cD cM wph vy cA cD cU cM rmrtsect.d rmrtsect.m rmrtsect.u
      rmrtsect.a rmrtsect.n rmrtsectf wph vy cA cD cU cM rmrtsect.d rmrtsect.m
      rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectss wph cM cU cima cM cM ccnv cD
      cima cima cD cU cM ccnv cD cima cM rmrtsect.u imaeq2i wph cM cM ccnv cD
      cima cima cD cM crn cin cD wph cM wfun cM cM ccnv cD cima cima cD cM crn
      cin wceq wph cc cc cM wph vy cA cD cU cM rmrtsect.d rmrtsect.m
      rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectf ffund cD cM funimacnv syl cD
      cM crn inss1 eqsstrdi eqsstrid fssrescdmd $.
  $( Continuity of the restricted map into the slit plane. $)
  rmrtsectresc $p |- ( ph -> ( M |` U ) e. ( U -cn-> D ) ) $=
    wph cM cU cres cU cD ccncf co wcel cU cD cM cU cres wf wph vy cA cD cU cM
      rmrtsect.d rmrtsect.m rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectresf wph
      cD cc wss cM cU cres cU cc ccncf co wcel cM cU cres cU cD ccncf co wcel
      cU cD cM cU cres wf wb cD cc wss wph cD cc cmnf cc0 cioc co cdif cc
      rmrtsect.d cc cmnf cc0 cioc co difss eqsstri a1i wph cM cc cc ccncf co
      wcel cM cU cres cU cc ccncf co wcel wph vy cA cD cU cM rmrtsect.d
      rmrtsect.m rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectm wph cU cc wss cM
      cc cc ccncf co wcel cM cU cres cU cc ccncf co wcel wi wph vy cA cD cU cM
      rmrtsect.d rmrtsect.m rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectss cc cc
      cU cM rescncf syl mpd cU cc cD cM cU cres cncfcdm syl2anc mpbird $.
  $( The principal square root is continuous after the coordinate change. $)
  rmrtsectinner $p |- ( ph -> ( ( sqrt |` D ) o. ( M |` U ) ) e. ( U -cn-> CC
    ) ) $=
    wph cU cD cc cM cU cres csqrt cD cres wph vy cA cD cU cM rmrtsect.d
      rmrtsect.m rmrtsect.u rmrtsect.a rmrtsect.n rmrtsectresc csqrt cD cres
      cD cc ccncf co wcel wph cD rmrtsect.d sqrtcn a1i cncfco $.
$}

${
  $d A y $.
  $d A t $.
  rmrtlift.d $e |- D = ( CC \ ( -oo (,] 0 ) ) $.
  rmrtlift.m $e |- M = ( y e. CC |-> ( y / A ) ) $.
  rmrtlift.u $e |- U = ( `' M " D ) $.
  rmrtlift.a $e |- ( ph -> A e. CC ) $.
  rmrtlift.n $e |- ( ph -> A =/= 0 ) $.
  rmrtlift.g $e |- G = ( ( t e. CC |-> ( ( sqrt ` A ) x. t ) ) o. ( ( sqrt |`
    D ) o. ( M |` U ) ) ) $.
  $( A continuous square root on the chosen neighbourhood, normalized at its
    center. $)
  rmrtsectcn $p |- ( ph -> G e. ( U -cn-> CC ) ) $=
    wph cG vt cc cA csqrt cfv vt cv cmul co cmpt csqrt cD cres cM cU cres ccom
      ccom cU cc ccncf co rmrtlift.g wph cU cc cc csqrt cD cres cM cU cres
      ccom vt cc cA csqrt cfv vt cv cmul co cmpt wph vy cA cD cU cM rmrtlift.d
      rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtsectinner wph cA csqrt
      cfv cc wcel vt cc cA csqrt cfv vt cv cmul co cmpt cc cc ccncf co wcel
      wph cA rmrtlift.a sqrtcld vt cA csqrt cfv vt cc cA csqrt cfv vt cv cmul
      co cmpt vt cc cA csqrt cfv vt cv cmul co cmpt eqid mulc1cncf syl cncfco
      eqeltrid $.
  $( The local section is complex valued. $)
  rmrtsectgf $p |- ( ph -> G : U --> CC ) $=
    wph cG cU cc ccncf co wcel cU cc cG wf wph vy vt cA cD cU cG cM rmrtlift.d
      rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtlift.g rmrtsectcn cU cc
      cG cncff syl $.
${
  $d x y $.
  $d x t $.
  $( Pointwise value after the coordinate change and the principal square
    root. $)
  rmrtsectinnerv $p |- ( ( ph /\ x e. U ) -> ( ( ( sqrt |` D ) o. ( M |` U ) )
    ` x ) = ( sqrt ` ( x / A ) ) ) $=
    wph vx cv cU wcel wa vx cv csqrt cD cres cM cU cres ccom cfv vx cv cM cU
      cres cfv csqrt cD cres cfv vx cv cM cU cres cfv csqrt cfv vx cv cA cdiv
      co csqrt cfv wph vx cv cU wcel wa cU cD vx cv csqrt cD cres cM cU cres
      wph cU cD cM cU cres wf vx cv cU wcel wph vy cA cD cU cM rmrtlift.d
      rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtsectresf adantr wph vx
      cv cU wcel simpr fvco3d wph vx cv cU wcel wa vx cv cM cU cres cfv cD
      csqrt wph vx cv cU wcel wa cU cD vx cv cM cU cres wph cU cD cM cU cres
      wf vx cv cU wcel wph vy cA cD cU cM rmrtlift.d rmrtlift.m rmrtlift.u
      rmrtlift.a rmrtlift.n rmrtsectresf adantr wph vx cv cU wcel simpr
      ffvelcdmd fvresd wph vx cv cU wcel wa vx cv cM cU cres cfv vx cv cA cdiv
      co csqrt wph vx cv cU wcel wa vx cv cM cU cres cfv vx cv cM cfv vx cv cA
      cdiv co wph vx cv cU wcel wa vx cv cU cM wph vx cv cU wcel simpr fvresd
      wph vx cv cU wcel wa vy cA cM vx cv rmrtlift.m wph cA cc wcel vx cv cU
      wcel rmrtlift.a adantr wph cA cc0 wne vx cv cU wcel rmrtlift.n adantr
      wph cU cc vx cv wph vy cA cD cU cM rmrtlift.d rmrtlift.m rmrtlift.u
      rmrtlift.a rmrtlift.n rmrtsectss sselda rmrtquot eqtrd fveq2d 3eqtrd $.
  $( Formula for the continuous local section. $)
  rmrtsectv $p |- ( ( ph /\ x e. U ) -> ( G ` x ) = ( ( sqrt ` A ) x. ( sqrt `
    ( x / A ) ) ) ) $=
    wph vx cv cU wcel wa vx cv cG cfv vx cv csqrt cD cres cM cU cres ccom cfv
      vt cc cA csqrt cfv vt cv cmul co cmpt cfv vx cv cA cdiv co csqrt cfv vt
      cc cA csqrt cfv vt cv cmul co cmpt cfv cA csqrt cfv vx cv cA cdiv co
      csqrt cfv cmul co wph vx cv cU wcel wa vx cv cG cfv vx cv vt cc cA csqrt
      cfv vt cv cmul co cmpt csqrt cD cres cM cU cres ccom ccom cfv vx cv
      csqrt cD cres cM cU cres ccom cfv vt cc cA csqrt cfv vt cv cmul co cmpt
      cfv vx cv cG vt cc cA csqrt cfv vt cv cmul co cmpt csqrt cD cres cM cU
      cres ccom ccom rmrtlift.g fveq1i wph vx cv cU wcel wa cU cc vx cv vt cc
      cA csqrt cfv vt cv cmul co cmpt csqrt cD cres cM cU cres ccom wph cU cc
      csqrt cD cres cM cU cres ccom wf vx cv cU wcel wph csqrt cD cres cM cU
      cres ccom cU cc ccncf co wcel cU cc csqrt cD cres cM cU cres ccom wf wph
      vy cA cD cU cM rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n
      rmrtsectinner cU cc csqrt cD cres cM cU cres ccom cncff syl adantr wph
      vx cv cU wcel simpr fvco3d eqtrid wph vx cv cU wcel wa vx cv csqrt cD
      cres cM cU cres ccom cfv vx cv cA cdiv co csqrt cfv vt cc cA csqrt cfv
      vt cv cmul co cmpt wph vx vy vt cA cD cU cG cM rmrtlift.d rmrtlift.m
      rmrtlift.u rmrtlift.a rmrtlift.n rmrtlift.g rmrtsectinnerv fveq2d wph vx
      cv cU wcel wa vx cv cA cdiv co csqrt cfv cc wcel cA csqrt cfv vx cv cA
      cdiv co csqrt cfv cmul co cc wcel vx cv cA cdiv co csqrt cfv vt cc cA
      csqrt cfv vt cv cmul co cmpt cfv cA csqrt cfv vx cv cA cdiv co csqrt cfv
      cmul co wceq wph vx cv cU wcel wa vx cv cA cdiv co wph vx cv cU wcel wa
      vx cv cA wph cU cc vx cv wph vy cA cD cU cM rmrtlift.d rmrtlift.m
      rmrtlift.u rmrtlift.a rmrtlift.n rmrtsectss sselda wph cA cc wcel vx cv
      cU wcel rmrtlift.a adantr wph cA cc0 wne vx cv cU wcel rmrtlift.n adantr
      divcld sqrtcld wph vx cv cU wcel wa cA csqrt cfv vx cv cA cdiv co csqrt
      cfv wph cA csqrt cfv cc wcel vx cv cU wcel wph cA rmrtlift.a sqrtcld
      adantr wph vx cv cU wcel wa vx cv cA cdiv co wph vx cv cU wcel wa vx cv
      cA wph cU cc vx cv wph vy cA cD cU cM rmrtlift.d rmrtlift.m rmrtlift.u
      rmrtlift.a rmrtlift.n rmrtsectss sselda wph cA cc wcel vx cv cU wcel
      rmrtlift.a adantr wph cA cc0 wne vx cv cU wcel rmrtlift.n adantr divcld
      sqrtcld mulcld vt vx cv cA cdiv co csqrt cfv cA csqrt cfv vt cv cmul co
      cA csqrt cfv vx cv cA cdiv co csqrt cfv cmul co cc cc vt cc cA csqrt cfv
      vt cv cmul co cmpt vt cv vx cv cA cdiv co csqrt cfv cA csqrt cfv cmul
      oveq2 vt cc cA csqrt cfv vt cv cmul co cmpt eqid fvmptg syl2anc 3eqtrd
      $.
  $( Squaring the value of the local section recovers its argument. $)
  rmrtsectsq $p |- ( ( ph /\ x e. U ) -> ( ( G ` x ) ^ 2 ) = x ) $=
    wph vx cv cU wcel wa vx cv cG cfv c2 cexp co cA csqrt cfv vx cv cA cdiv co
      csqrt cfv cmul co c2 cexp co vx cv wph vx cv cU wcel wa vx cv cG cfv cA
      csqrt cfv vx cv cA cdiv co csqrt cfv cmul co c2 cexp wph vx vy vt cA cD
      cU cG cM rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n
      rmrtlift.g rmrtsectv oveq1d wph vx cv cU wcel wa cA csqrt cfv vx cv cA
      cdiv co csqrt cfv cmul co c2 cexp co cA csqrt cfv c2 cexp co vx cv cA
      cdiv co csqrt cfv c2 cexp co cmul co cA vx cv cA cdiv co cmul co vx cv
      wph vx cv cU wcel wa cA csqrt cfv vx cv cA cdiv co csqrt cfv wph cA
      csqrt cfv cc wcel vx cv cU wcel wph cA rmrtlift.a sqrtcld adantr wph vx
      cv cU wcel wa vx cv cA cdiv co wph vx cv cU wcel wa vx cv cA wph cU cc
      vx cv wph vy cA cD cU cM rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a
      rmrtlift.n rmrtsectss sselda wph cA cc wcel vx cv cU wcel rmrtlift.a
      adantr wph cA cc0 wne vx cv cU wcel rmrtlift.n adantr divcld sqrtcld
      sqmuld wph vx cv cU wcel wa cA csqrt cfv c2 cexp co cA vx cv cA cdiv co
      csqrt cfv c2 cexp co vx cv cA cdiv co cmul wph vx cv cU wcel wa cA cc
      wcel cA csqrt cfv c2 cexp co cA wceq wph cA cc wcel vx cv cU wcel
      rmrtlift.a adantr cA sqrtth syl wph vx cv cU wcel wa vx cv cA cdiv co cc
      wcel vx cv cA cdiv co csqrt cfv c2 cexp co vx cv cA cdiv co wceq wph vx
      cv cU wcel wa vx cv cA wph cU cc vx cv wph vy cA cD cU cM rmrtlift.d
      rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtsectss sselda wph cA cc
      wcel vx cv cU wcel rmrtlift.a adantr wph cA cc0 wne vx cv cU wcel
      rmrtlift.n adantr divcld vx cv cA cdiv co sqrtth syl oveq12d wph vx cv
      cU wcel wa vx cv cA wph cU cc vx cv wph vy cA cD cU cM rmrtlift.d
      rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtsectss sselda wph cA cc
      wcel vx cv cU wcel rmrtlift.a adantr wph cA cc0 wne vx cv cU wcel
      rmrtlift.n adantr divcan2d 3eqtrd eqtrd $.
${
  $d x G $.
  $d x U $.
  rmrtlift.h $e |- H = ( x e. U |-> -u ( G ` x ) ) $.
  $( The opposite local section is also continuous. $)
  rmrtsectneg $p |- ( ph -> H e. ( U -cn-> CC ) ) $=
    wph cG cU cc ccncf co wcel cH cU cc ccncf co wcel wph vy vt cA cD cU cG cM
      rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtlift.g
      rmrtsectcn vx cU cG cH rmrtlift.h negfcncf syl $.
  $( The two sections have opposite values. $)
  rmrtsectnegv $p |- ( ( ph /\ x e. U ) -> ( H ` x ) = -u ( G ` x ) ) $=
    wph vx cU vx cv cG cfv cneg cH cc cH vx cU vx cv cG cfv cneg cmpt wceq wph
      rmrtlift.h a1i wph vx cv cU wcel wa vx cv cG cfv wph cU cc vx cv cG wph
      vy vt cA cD cU cG cM rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a
      rmrtlift.n rmrtlift.g rmrtsectgf ffvelcdmda negcld fvmpt2d $.
  $( The opposite section is a second right inverse of squaring. $)
  rmrtsectnegsq $p |- ( ( ph /\ x e. U ) -> ( ( H ` x ) ^ 2 ) = x ) $=
    wph vx cv cU wcel wa vx cv cH cfv c2 cexp co vx cv cG cfv cneg c2 cexp co
      vx cv cG cfv c2 cexp co vx cv wph vx cv cU wcel wa vx cv cH cfv vx cv cG
      cfv cneg c2 cexp wph vx vy vt cA cD cU cG cH cM rmrtlift.d rmrtlift.m
      rmrtlift.u rmrtlift.a rmrtlift.n rmrtlift.g rmrtlift.h rmrtsectnegv
      oveq1d wph vx cv cU wcel wa vx cv cG cfv wph cU cc vx cv cG wph vy vt cA
      cD cU cG cM rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n
      rmrtlift.g rmrtsectgf ffvelcdmda sqnegd wph vx vy vt cA cD cU cG cM
      rmrtlift.d rmrtlift.m rmrtlift.u rmrtlift.a rmrtlift.n rmrtlift.g
      rmrtsectsq 3eqtrd $.
$}

$}

$}
