import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from itertools import product

def tile(region):
    if not region:
        return []
    x,y=min(region)
    for i in (x-1,x):
        for j in (y-1,y):
            box=set(product((i,i+1),(j,j+1)))
            for skip in sorted(box-{(x,y)}):
                piece=box-{skip}
                if piece<=region:
                    rest=tile(region-piece)
                    if rest is not None:
                        return [piece]+rest

fig,axes=plt.subplots(1,3,figsize=(12,3.3))
fig.subplots_adjust(0,0,1,1,wspace=.02)
for ax,rows,caption in zip(axes,[(5,4,4,4,1),(5,5,4,3,1),(6,6,5,5,5)],['Exception E3','Same area, tileable','A 5 × 5 square fits']):
    cells={(x,y) for y,r in enumerate(rows) for x in range(r)}
    pieces=tile(cells)
    assert (pieces is None)==(caption=='Exception E3')
    ax.set(xlim=(-.5,7.5),ylim=(6.4,-.2),aspect='equal')
    ax.axis('off')
    off=(7-rows[0])/2
    for i,piece in enumerate(pieces or [cells]):
        color=['#155e75','#f2b450','#35a49b','#715995','#387fa9','#c96541','#94c6bf','#d6983e','#334e6b'][i] if pieces else '#f7ddd4'
        for x,y in piece:
            ax.add_patch(Rectangle((x+off,y),1,1,facecolor=color))
            for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
                if (x+dx,y+dy) not in piece or not pieces:
                    a=x+off+(dx==1)
                    b=y+(dy==1)
                    ax.plot([a,a+abs(dy)],[b,b+abs(dx)],color='#803d34' if not pieces else 'white',lw=1.4 if pieces else .85)
    ax.text(3.5,5.72,caption,ha='center',va='center',weight='bold',color='#183b52',size=16)
plt.savefig('hero.png',dpi=220)
