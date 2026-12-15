from pathlib import Path
s=Path("v2.h").read_text()
s=s.replace("inline bool pass(const int*r,int n){", """inline V actual[101];
inline bool pass(const int*r,int n){""")
s=s.replace(" auto fwd=[&]", """ for(int i=4;i<=100;i++) assert(any(dom[i]&actual[i]));
 V q=actual[17]|actual[20]|actual[23]|actual[60]|actual[63]|actual[80]|actual[83]|actual[88];
 assert(!any(req&~q));
 auto fwd=[&]""")
s=s.replace('dom[i]=x;', 'dom[i]=x;assert(any(x&actual[i]));')
s=s.replace('V e=flip?E:~E,o=~e;', 'V e=flip?E:~E,o=~e;if(!any(actual[4]&e))continue;')
Path("instrument.h").write_text(s)
